import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg8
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

/- HOL4: export_x64_x64_export_v =
  Closure (merge_env from_wordProg_env_360 init_env) «v5»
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
                                                          [App Opapp
                                                             [Var (Short «export_x64_startup»); Var (Short «v7»)];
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
                                                                            [Lit (StrLit «\n»);
                                                                             Con (SOME (Short «[]»)) []]]]]]];
                                                           App Opapp
                                                             [App Opapp
                                                                [Var (Short «misc_smartappend»);
                                                                 App Opapp
                                                                   [Var (Short «export_x64_ffi_asm»);
                                                                    App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «list_rev»); Var (Short «v5»)];
                                                                       Con (SOME (Short «[]»)) []]]];
                                                              Con (SOME (Short «List»))
                                                                [Con (SOME (Short «::»))
                                                                   [Lit (StrLit «cake_install:\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit
                                                                         (StrLit
                                                                            «     pushq   %rax                            # return address\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit
                                                                            (StrLit
                                                                               «     pushq   %rax                            # keep %rsp 16-byte aligned\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit
                                                                               (StrLit
                                                                                  «     callq   wcdecl(cml_install)\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit
                                                                                  (StrLit
                                                                                     «     movq    %rax, %rdi                      # destination back in ptr_reg\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (StrLit «     popq    %rax\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (StrLit «     ret\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit
                                                                                           (StrLit «     .p2align 4\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (StrLit «\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit
                                                                                                 (StrLit «cake_exit:\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit
                                                                                                    (StrLit
                                                                                                       «     jmp     cml_return\n»);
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
                                                                                                                «cake_main:\n»);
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
                                                                                                                      «/* Generated machine code follows */\n»);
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
                                                                                                                      []]]]]]]]]]]]]]]]]]]]])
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
                                                                            [Lit (StrLit «\n»);
                                                                             Con (SOME (Short «[]»)) []]]]]]];
                                                           App Opapp
                                                             [App Opapp
                                                                [Var (Short «misc_smartappend»);
                                                                 App Opapp
                                                                   [Var (Short «export_x64_ffi_asm»);
                                                                    App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «list_rev»); Var (Short «v5»)];
                                                                       Con (SOME (Short «[]»)) []]]];
                                                              Con (SOME (Short «List»))
                                                                [Con (SOME (Short «::»))
                                                                   [Lit (StrLit «cake_install:\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit
                                                                         (StrLit
                                                                            «     pushq   %rax                            # return address\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit
                                                                            (StrLit
                                                                               «     pushq   %rax                            # keep %rsp 16-byte aligned\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit
                                                                               (StrLit
                                                                                  «     callq   wcdecl(cml_install)\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit
                                                                                  (StrLit
                                                                                     «     movq    %rax, %rdi                      # destination back in ptr_reg\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (StrLit «     popq    %rax\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (StrLit «     ret\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit
                                                                                           (StrLit «     .p2align 4\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (StrLit «\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit
                                                                                                 (StrLit «cake_exit:\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit
                                                                                                    (StrLit
                                                                                                       «     callq   cdecl(cml_exit)\n»);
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
                                                                                                                «cake_main:\n»);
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
                                                                                                                      «/* Generated machine code follows */\n»);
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
                                                                                                                      []]]]]]]]]]]]]]]]]]]]])]]]]]];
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
                                         App Opapp [Var (Short «export_emit_symbols»); Var (Short «v1»)]]]]];
                             App Opapp
                               [App Opapp
                                  [Var (Short «misc_smartappend»);
                                   If (Var (Short «v7»))
                                     (App Opapp
                                        [App Opapp
                                           [Var (Short «misc_smartappend»);
                                            Con (SOME (Short «List»))
                                              [Con (SOME (Short «::»))
                                                 [Lit
                                                    (StrLit «\n/* Windows Compatibility for CakeML FFI interface */\n\n»);
                                                  Con (SOME (Short «[]»)) []]]];
                                         App Opapp
                                           [App Opapp
                                              [Var (Short «misc_smartappend»);
                                               App Opapp
                                                 [Var (Short «export_x64_windows_ffi_asm»);
                                                  App Opapp
                                                    [App Opapp [Var (Short «list_rev»); Var (Short «v5»)];
                                                     Con (SOME (Short «[]»)) []]]];
                                            Con (SOME (Short «List»))
                                              [Con (SOME (Short «::»))
                                                 [Lit (StrLit «windows_cml_install:\n»);
                                                  Con (SOME (Short «::»))
                                                    [Lit (StrLit «     movq    %rcx, %r9\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit (StrLit «     movq    %rdx, %r8\n»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «     movq    %rsi, %rdx\n»);
                                                           Con (SOME (Short «::»))
                                                             [Lit (StrLit «     movq    %rdi, %rcx\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     jmp     cdecl(cml_install)\n»);
                                                                 Con (SOME (Short «[]»)) []]]]]]]]]])
                                     (App Opapp
                                        [App Opapp
                                           [Var (Short «misc_smartappend»);
                                            Con (SOME (Short «List»))
                                              [Con (SOME (Short «::»))
                                                 [Lit
                                                    (StrLit «\n/* Windows Compatibility for CakeML FFI interface */\n\n»);
                                                  Con (SOME (Short «[]»)) []]]];
                                         App Opapp
                                           [App Opapp
                                              [Var (Short «misc_smartappend»);
                                               App Opapp
                                                 [Var (Short «export_x64_windows_ffi_asm»);
                                                  App Opapp
                                                    [App Opapp [Var (Short «list_rev»); Var (Short «v5»)];
                                                     Con (SOME (Short «[]»)) []]]];
                                            Con (SOME (Short «List»))
                                              [Con (SOME (Short «::»))
                                                 [Lit (StrLit «windows_cml_install:\n»);
                                                  Con (SOME (Short «::»))
                                                    [Lit (StrLit «     movq    %rcx, %r9\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit (StrLit «     movq    %rdx, %r8\n»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «     movq    %rsi, %rdx\n»);
                                                           Con (SOME (Short «::»))
                                                             [Lit (StrLit «     movq    %rdi, %rcx\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     jmp     cdecl(cml_install)\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «windows_cml_exit:\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «     movq    %rcx, %r9\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «     movq    %rdx, %r8\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «     movq    %rsi, %rdx\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «     movq    %rdi, %rcx\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit
                                                                                     (StrLit
                                                                                        «     callq   cdecl(cml_exit)\n»);
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]])];
                                If (Var (Short «v7»))
                                  (App Opapp
                                     [App Opapp
                                        [Var (Short «misc_smartappend»);
                                         Con (SOME (Short «List»))
                                           [Con (SOME (Short «::»))
                                              [Lit (StrLit «cml_enter:\n»);
                                               Con (SOME (Short «::»))
                                                 [Lit (StrLit «     sub     $0x30, %rsp\n»);
                                                  Con (SOME (Short «::»))
                                                    [Lit (StrLit «     movq    %r12, -0x8(%rbp)\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit (StrLit «     movq    %r13, -0x10(%rbp)\n»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «     movq    %r14, -0x18(%rbp)\n»);
                                                           Con (SOME (Short «::»))
                                                             [Lit (StrLit «     movq    %r15, -0x20(%rbp)\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     movq    %rbx, -0x28(%rbp)\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     jmp     cake_main\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «windows_cake_enter:\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «     movq    %rcx, %rdi\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «     movq    %rdx, %rsi\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit
                                                                                     (StrLit «     movq    %r8, %rdx\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit
                                                                                        (StrLit
                                                                                           «     movq    %r9, %rcx\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (StrLit «\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (StrLit «cake_enter:\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit
                                                                                                 (StrLit
                                                                                                    «     pushq   %rbp\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit
                                                                                                    (StrLit
                                                                                                       «     movq    %rsp, %rbp\n»);
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit
                                                                                                       (StrLit
                                                                                                          «     sub     $0x30, %rsp\n»);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Lit
                                                                                                          (StrLit
                                                                                                             «     movq    %r12, -0x8(%rbp)\n»);
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [Lit
                                                                                                             (StrLit
                                                                                                                «     movq    %r13, -0x10(%rbp)\n»);
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Lit
                                                                                                                (StrLit
                                                                                                                   «     movq    %r14, -0x18(%rbp)\n»);
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Lit
                                                                                                                   (StrLit
                                                                                                                      «     movq    %r15, -0x20(%rbp)\n»);
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «::»))
                                                                                                                   [Lit
                                                                                                                      (StrLit
                                                                                                                         «     movq    %rbx, -0x28(%rbp)\n»);
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Lit
                                                                                                                         (StrLit
                                                                                                                            «     movq    can_enter(%rip), %r11\n»);
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [Lit
                                                                                                                            (StrLit
                                                                                                                               «     cmp     $0, %r11\n»);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «::»))
                                                                                                                            [Lit
                                                                                                                               (StrLit
                                                                                                                                  «     je      cake_err3\n»);
                                                                                                                             Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «::»))
                                                                                                                               [Lit
                                                                                                                                  (StrLit
                                                                                                                                     «     movq    $0, can_enter(%rip)\n»);
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «::»))
                                                                                                                                  [Lit
                                                                                                                                     (StrLit
                                                                                                                                        «     movq    ret_base(%rip), %r14\n»);
                                                                                                                                   Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «::»))
                                                                                                                                     [Lit
                                                                                                                                        (StrLit
                                                                                                                                           «     movq    ret_stack(%rip), %r12\n»);
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «::»))
                                                                                                                                        [Lit
                                                                                                                                           (StrLit
                                                                                                                                              «     movq    ret_stackend(%rip), %r13\n»);
                                                                                                                                         Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «::»))
                                                                                                                                           [Lit
                                                                                                                                              (StrLit
                                                                                                                                                 «     lea     cake_return(%rip), %rax\n»);
                                                                                                                                            Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «::»))
                                                                                                                                              [Lit
                                                                                                                                                 (StrLit
                                                                                                                                                    «     jmp     *%r10\n»);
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
                                                                                                                                                             «cml_return:\n»);
                                                                                                                                                        Con
                                                                                                                                                          (SOME
                                                                                                                                                             (Short
                                                                                                                                                                «::»))
                                                                                                                                                          [Lit
                                                                                                                                                             (StrLit
                                                                                                                                                                «     movq    %r14, ret_base(%rip)\n»);
                                                                                                                                                           Con
                                                                                                                                                             (SOME
                                                                                                                                                                (Short
                                                                                                                                                                   «::»))
                                                                                                                                                             [Lit
                                                                                                                                                                (StrLit
                                                                                                                                                                   «     movq    %r12, ret_stack(%rip)\n»);
                                                                                                                                                              Con
                                                                                                                                                                (SOME
                                                                                                                                                                   (Short
                                                                                                                                                                      «::»))
                                                                                                                                                                [Lit
                                                                                                                                                                   (StrLit
                                                                                                                                                                      «     movq    %r13, ret_stackend(%rip)\n»);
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
                                                                                                                                                                               «     movq    $1, can_enter(%rip)\n»);
                                                                                                                                                                          Con
                                                                                                                                                                            (SOME
                                                                                                                                                                               (Short
                                                                                                                                                                                  «::»))
                                                                                                                                                                            [Lit
                                                                                                                                                                               (StrLit
                                                                                                                                                                                  «     mov     %edi, %eax\n»);
                                                                                                                                                                             Con
                                                                                                                                                                               (SOME
                                                                                                                                                                                  (Short
                                                                                                                                                                                     «::»))
                                                                                                                                                                               [Lit
                                                                                                                                                                                  (StrLit
                                                                                                                                                                                     «     movq    -0x28(%rbp),%rbx\n»);
                                                                                                                                                                                Con
                                                                                                                                                                                  (SOME
                                                                                                                                                                                     (Short
                                                                                                                                                                                        «::»))
                                                                                                                                                                                  [Lit
                                                                                                                                                                                     (StrLit
                                                                                                                                                                                        «     movq    -0x20(%rbp),%r15\n»);
                                                                                                                                                                                   Con
                                                                                                                                                                                     (SOME
                                                                                                                                                                                        (Short
                                                                                                                                                                                           «::»))
                                                                                                                                                                                     [Lit
                                                                                                                                                                                        (StrLit
                                                                                                                                                                                           «     movq    -0x18(%rbp),%r14\n»);
                                                                                                                                                                                      Con
                                                                                                                                                                                        (SOME
                                                                                                                                                                                           (Short
                                                                                                                                                                                              «::»))
                                                                                                                                                                                        [Lit
                                                                                                                                                                                           (StrLit
                                                                                                                                                                                              «     movq    -0x10(%rbp),%r13\n»);
                                                                                                                                                                                         Con
                                                                                                                                                                                           (SOME
                                                                                                                                                                                              (Short
                                                                                                                                                                                                 «::»))
                                                                                                                                                                                           [Lit
                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                 «     movq    -0x8(%rbp),%r12\n»);
                                                                                                                                                                                            Con
                                                                                                                                                                                              (SOME
                                                                                                                                                                                                 (Short
                                                                                                                                                                                                    «::»))
                                                                                                                                                                                              [Lit
                                                                                                                                                                                                 (StrLit
                                                                                                                                                                                                    «     leave\n»);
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
                                                                                                                                                                                                                «cake_err3:\n»);
                                                                                                                                                                                                           Con
                                                                                                                                                                                                             (SOME
                                                                                                                                                                                                                (Short
                                                                                                                                                                                                                   «::»))
                                                                                                                                                                                                             [Lit
                                                                                                                                                                                                                (StrLit
                                                                                                                                                                                                                   «     pushq   %rax\n»);
                                                                                                                                                                                                              Con
                                                                                                                                                                                                                (SOME
                                                                                                                                                                                                                   (Short
                                                                                                                                                                                                                      «::»))
                                                                                                                                                                                                                [Lit
                                                                                                                                                                                                                   (StrLit
                                                                                                                                                                                                                      «     movq    $3, %rdi\n»);
                                                                                                                                                                                                                 Con
                                                                                                                                                                                                                   (SOME
                                                                                                                                                                                                                      (Short
                                                                                                                                                                                                                         «::»))
                                                                                                                                                                                                                   [Lit
                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                         «     jmp     wcdecl(cml_err)\n»);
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
                                                                                                                                                                                                                                  «windows_cml_err:\n»);
                                                                                                                                                                                                                             Con
                                                                                                                                                                                                                               (SOME
                                                                                                                                                                                                                                  (Short
                                                                                                                                                                                                                                     «::»))
                                                                                                                                                                                                                               [Lit
                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                     «     movq    %rcx, %r9\n»);
                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                  (SOME
                                                                                                                                                                                                                                     (Short
                                                                                                                                                                                                                                        «::»))
                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                     (StrLit
                                                                                                                                                                                                                                        «     movq    %rdx, %r8\n»);
                                                                                                                                                                                                                                   Con
                                                                                                                                                                                                                                     (SOME
                                                                                                                                                                                                                                        (Short
                                                                                                                                                                                                                                           «::»))
                                                                                                                                                                                                                                     [Lit
                                                                                                                                                                                                                                        (StrLit
                                                                                                                                                                                                                                           «     movq    %rsi, %rdx\n»);
                                                                                                                                                                                                                                      Con
                                                                                                                                                                                                                                        (SOME
                                                                                                                                                                                                                                           (Short
                                                                                                                                                                                                                                              «::»))
                                                                                                                                                                                                                                        [Lit
                                                                                                                                                                                                                                           (StrLit
                                                                                                                                                                                                                                              «     movq    %rdi, %rcx\n»);
                                                                                                                                                                                                                                         Con
                                                                                                                                                                                                                                           (SOME
                                                                                                                                                                                                                                              (Short
                                                                                                                                                                                                                                                 «::»))
                                                                                                                                                                                                                                           [Lit
                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                 «     jmp     cdecl(cml_err)\n»);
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
                                                                                                                                                                                                                                                 []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
                                      App Opapp
                                        [App Opapp [Var (Short «export_x64_export_funcs»); Var (Short «v1»)];
                                         Var (Short «v4»)]]) (Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []])]])))))))) -/
def export_x64_x64_export_v : v :=
  Closure (merge_env from_wordProg_env_360 init_env) (implode (lit "v5"))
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
                                                        [Ident
                                                            («namespace».Short (implode (lit "export_data_section"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 46)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 113)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 117)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 97)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 100)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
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
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "export_words_line"))),
                                                                  Lit (StrLit (implode (lit "\t.quad ")))],
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "export_word_to_string")))]],
                                                      Ident («namespace».Short (implode (lit "v3")))]],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                                      Con (some («namespace».Short (implode (lit "List"))))
                                                        [Ident
                                                            («namespace».Short (implode (lit "export_data_buffer")))]],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "export_x64_startup"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))],
                                                              Ident («namespace».Short (implode (lit "v6")))]],
                                                      ast.If (Ident («namespace».Short (implode (lit "v7"))))
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "misc_smartappend"))),
                                                                Con (some («namespace».Short (implode (lit "List"))))
                                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode
                                                                              (lit
                                                                                "/* CakeML FFI interface (each block is 16 bytes long) */\n"))),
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
                                                                                      (lit "     .p2align 4\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (StrLit (implode (lit "\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]]]],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "misc_smartappend"))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "export_x64_ffi_asm"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "list_rev"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v5")))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]],
                                                                Con (some («namespace».Short (implode (lit "List"))))
                                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "cake_install:\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode
                                                                                  (lit
                                                                                    "     pushq   %rax                            # return address\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit
                                                                                        "     pushq   %rax                            # keep %rsp 16-byte aligned\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "     callq   wcdecl(cml_install)\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     movq    %rax, %rdi                      # destination back in ptr_reg\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "     popq    %rax\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "     ret\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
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
                                                                                                                    "cake_exit:\n"))),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Lit
                                                                                                                  (StrLit
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "     jmp     cml_return\n"))),
                                                                                                                Con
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
                                                                                                                                          []]]]]]]]]]]]]]]]]]]]])
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "misc_smartappend"))),
                                                                Con (some («namespace».Short (implode (lit "List"))))
                                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode
                                                                              (lit
                                                                                "/* CakeML FFI interface (each block is 16 bytes long) */\n"))),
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
                                                                                      (lit "     .p2align 4\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (StrLit (implode (lit "\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]]]],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "misc_smartappend"))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "export_x64_ffi_asm"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "list_rev"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v5")))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]],
                                                                Con (some («namespace».Short (implode (lit "List"))))
                                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "cake_install:\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode
                                                                                  (lit
                                                                                    "     pushq   %rax                            # return address\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit
                                                                                        "     pushq   %rax                            # keep %rsp 16-byte aligned\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "     callq   wcdecl(cml_install)\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     movq    %rax, %rdi                      # destination back in ptr_reg\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "     popq    %rax\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "     ret\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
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
                                                                                                                    "cake_exit:\n"))),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Lit
                                                                                                                  (StrLit
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "     callq   cdecl(cml_exit)\n"))),
                                                                                                                Con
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
                                                                                                                                          []]]]]]]]]]]]]]]]]]]]])]]]]]],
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
                                        [Ident («namespace».Short (implode (lit "export_emit_symbols"))),
                                          Ident («namespace».Short (implode (lit "v1")))]]]]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "misc_smartappend"))),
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
                                                        "\n/* Windows Compatibility for CakeML FFI interface */\n\n"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "export_x64_windows_ffi_asm"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "list_rev"))),
                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con (some («namespace».Short (implode (lit "List"))))
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit "windows_cml_install:\n"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "     movq    %rcx, %r9\n"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (StrLit (implode (lit "     movq    %rdx, %r8\n"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (StrLit (implode (lit "     movq    %rsi, %rdx\n"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (StrLit (implode (lit "     movq    %rdi, %rcx\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode
                                                                          (lit "     jmp     cdecl(cml_install)\n"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]]]]]])
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                        Con (some («namespace».Short (implode (lit "List"))))
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit
                                                  (StrLit
                                                    (implode
                                                      (lit
                                                        "\n/* Windows Compatibility for CakeML FFI interface */\n\n"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "export_x64_windows_ffi_asm"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "list_rev"))),
                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con (some («namespace».Short (implode (lit "List"))))
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit "windows_cml_install:\n"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "     movq    %rcx, %r9\n"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (StrLit (implode (lit "     movq    %rdx, %r8\n"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (StrLit (implode (lit "     movq    %rsi, %rdx\n"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (StrLit (implode (lit "     movq    %rdi, %rcx\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode
                                                                          (lit "     jmp     cdecl(cml_install)\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode (lit "windows_cml_exit:\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode
                                                                                  (lit "     movq    %rcx, %r9\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit
                                                                                        "     movq    %rdx, %r8\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "     movq    %rsi, %rdx\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     movq    %rdi, %rcx\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "     callq   cdecl(cml_exit)\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]])],
                          ast.If (Ident («namespace».Short (implode (lit "v7"))))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                    Con (some («namespace».Short (implode (lit "List"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit "cml_enter:\n"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit "     sub     $0x30, %rsp\n"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "     movq    %r12, -0x8(%rbp)\n"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (StrLit (implode (lit "     movq    %r13, -0x10(%rbp)\n"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit
                                                              (StrLit
                                                                (implode (lit "     movq    %r14, -0x18(%rbp)\n"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit
                                                                  (StrLit
                                                                    (implode (lit "     movq    %r15, -0x20(%rbp)\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode
                                                                          (lit "     movq    %rbx, -0x28(%rbp)\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode (lit "     jmp     cake_main\n"))),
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
                                                                                      (lit "windows_cake_enter:\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "     movq    %rcx, %rdi\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     movq    %rdx, %rsi\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "     movq    %r8, %rdx\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "     movq    %r9, %rcx\n"))),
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
                                                                                                                    "     pushq   %rbp\n"))),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Lit
                                                                                                                  (StrLit
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "     movq    %rsp, %rbp\n"))),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Lit
                                                                                                                      (StrLit
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "     sub     $0x30, %rsp\n"))),
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "::"))))
                                                                                                                      [Lit
                                                                                                                          (StrLit
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "     movq    %r12, -0x8(%rbp)\n"))),
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "::"))))
                                                                                                                          [Lit
                                                                                                                              (StrLit
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "     movq    %r13, -0x10(%rbp)\n"))),
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "::"))))
                                                                                                                              [Lit
                                                                                                                                  (StrLit
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "     movq    %r14, -0x18(%rbp)\n"))),
                                                                                                                                Con
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "::"))))
                                                                                                                                  [Lit
                                                                                                                                      (StrLit
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "     movq    %r15, -0x20(%rbp)\n"))),
                                                                                                                                    Con
                                                                                                                                      (some
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "::"))))
                                                                                                                                      [Lit
                                                                                                                                          (StrLit
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "     movq    %rbx, -0x28(%rbp)\n"))),
                                                                                                                                        Con
                                                                                                                                          (some
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "::"))))
                                                                                                                                          [Lit
                                                                                                                                              (StrLit
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "     movq    can_enter(%rip), %r11\n"))),
                                                                                                                                            Con
                                                                                                                                              (some
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "::"))))
                                                                                                                                              [Lit
                                                                                                                                                  (StrLit
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "     cmp     $0, %r11\n"))),
                                                                                                                                                Con
                                                                                                                                                  (some
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "::"))))
                                                                                                                                                  [Lit
                                                                                                                                                      (StrLit
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "     je      cake_err3\n"))),
                                                                                                                                                    Con
                                                                                                                                                      (some
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "::"))))
                                                                                                                                                      [Lit
                                                                                                                                                          (StrLit
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "     movq    $0, can_enter(%rip)\n"))),
                                                                                                                                                        Con
                                                                                                                                                          (some
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "::"))))
                                                                                                                                                          [Lit
                                                                                                                                                              (StrLit
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "     movq    ret_base(%rip), %r14\n"))),
                                                                                                                                                            Con
                                                                                                                                                              (some
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "::"))))
                                                                                                                                                              [Lit
                                                                                                                                                                  (StrLit
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "     movq    ret_stack(%rip), %r12\n"))),
                                                                                                                                                                Con
                                                                                                                                                                  (some
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "::"))))
                                                                                                                                                                  [Lit
                                                                                                                                                                      (StrLit
                                                                                                                                                                        (implode
                                                                                                                                                                          (lit
                                                                                                                                                                            "     movq    ret_stackend(%rip), %r13\n"))),
                                                                                                                                                                    Con
                                                                                                                                                                      (some
                                                                                                                                                                        («namespace».Short
                                                                                                                                                                          (implode
                                                                                                                                                                            (lit
                                                                                                                                                                              "::"))))
                                                                                                                                                                      [Lit
                                                                                                                                                                          (StrLit
                                                                                                                                                                            (implode
                                                                                                                                                                              (lit
                                                                                                                                                                                "     lea     cake_return(%rip), %rax\n"))),
                                                                                                                                                                        Con
                                                                                                                                                                          (some
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "::"))))
                                                                                                                                                                          [Lit
                                                                                                                                                                              (StrLit
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "     jmp     *%r10\n"))),
                                                                                                                                                                            Con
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
                                                                                                                                                                                                    "     movq    %r14, ret_base(%rip)\n"))),
                                                                                                                                                                                            Con
                                                                                                                                                                                              (some
                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                  (implode
                                                                                                                                                                                                    (lit
                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                              [Lit
                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                    (implode
                                                                                                                                                                                                      (lit
                                                                                                                                                                                                        "     movq    %r12, ret_stack(%rip)\n"))),
                                                                                                                                                                                                Con
                                                                                                                                                                                                  (some
                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                      (implode
                                                                                                                                                                                                        (lit
                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                        (implode
                                                                                                                                                                                                          (lit
                                                                                                                                                                                                            "     movq    %r13, ret_stackend(%rip)\n"))),
                                                                                                                                                                                                    Con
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
                                                                                                                                                                                                                        "     movq    $1, can_enter(%rip)\n"))),
                                                                                                                                                                                                                Con
                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                            "     mov     %edi, %eax\n"))),
                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                "     movq    -0x28(%rbp),%rbx\n"))),
                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                    "     movq    -0x20(%rbp),%r15\n"))),
                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                        "     movq    -0x18(%rbp),%r14\n"))),
                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                            "     movq    -0x10(%rbp),%r13\n"))),
                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                "     movq    -0x8(%rbp),%r12\n"))),
                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                                    "     leave\n"))),
                                                                                                                                                                                                                                            Con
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
                                                                                                                                                                                                                                                                        "     pushq   %rax\n"))),
                                                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                                                            "     movq    $3, %rdi\n"))),
                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                                                "     jmp     wcdecl(cml_err)\n"))),
                                                                                                                                                                                                                                                                        Con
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
                                                                                                                                                                                                                                                                                            "windows_cml_err:\n"))),
                                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                                                                "     movq    %rcx, %r9\n"))),
                                                                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                                                                                    "     movq    %rdx, %r8\n"))),
                                                                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                                                                                        "     movq    %rsi, %rdx\n"))),
                                                                                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                                                                                            "     movq    %rdi, %rcx\n"))),
                                                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                                                                                "     jmp     cdecl(cml_err)\n"))),
                                                                                                                                                                                                                                                                                                        Con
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
                                                                                                                                                                                                                                                                                                              []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "export_x64_export_funcs"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Ident («namespace».Short (implode (lit "v4")))]])
                            (Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []])]]))))))))

/- HOL4: from_wordProg_env_361 = write «export_x64_x64_export» export_x64_x64_export_v from_wordProg_env_360 -/
def from_wordProg_env_361 : sem_env v :=
  write (implode (lit "export_x64_x64_export")) export_x64_x64_export_v from_wordProg_env_360

/- HOL4: PRESLANG_TAP_CONFIG_TYPE default_tap_config preslang_default_tap_config_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_361 init_env)
      (Con (SOME (Long «from_labProg» (Short «Recordtypetap_config»)))
         [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]) (build_state (refs ++ refs') po')
      preslang_default_tap_config_v ∧
    (no_change_refs
       (Con (SOME (Long «from_labProg» (Short «Recordtypetap_config»)))
          [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def preslang_default_tap_config_v : v := (HOL.Aux.specPick fun x => PRESLANG_TAP_CONFIG_TYPE default_tap_config x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_361 init_env)
          (Con
            (some
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "Recordtypetap_config")))))
            [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con
              (some
                («namespace».Long (implode (lit "from_labProg"))
                  («namespace».Short (implode (lit "Recordtypetap_config")))))
              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_362 = write «preslang_default_tap_config» preslang_default_tap_config_v from_wordProg_env_361 -/
def from_wordProg_env_362 : sem_env v :=
  write (implode (lit "preslang_default_tap_config")) preslang_default_tap_config_v from_wordProg_env_361

/- HOL4: BACKEND_CONFIG_TYPE x64_backend_config x64_config_x64_backend_config_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_362 init_env)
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
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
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
            [Var (Short «x64_config_x64_names»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
            [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
             Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)]; Con (SOME (Short «[]»)) [];
          Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) (build_state (refs ++ refs') po')
      x64_config_x64_backend_config_v ∧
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
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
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
             [Var (Short «x64_config_x64_names»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
             [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
              Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)];
           Con (SOME (Short «[]»)) []; Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def x64_config_x64_backend_config_v : v := (HOL.Aux.specPick fun x => BACKEND_CONFIG_TYPE x64_backend_config x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_362 init_env)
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
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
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
                [Ident («namespace».Short (implode (lit "x64_config_x64_names"))),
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
                  [Lit (IntLit (int_of_num 4)), Lit (IntLit (int_of_num 4)), Lit (IntLit (int_of_num 2)),
                    Lit (IntLit (int_of_num 32)),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Arch64")))))
                      [],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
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
                  [Ident («namespace».Short (implode (lit "x64_config_x64_names"))),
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

/- HOL4: from_wordProg_env_363 =
  write «x64_config_x64_backend_config» x64_config_x64_backend_config_v from_wordProg_env_362 -/
def from_wordProg_env_363 : sem_env v :=
  write (implode (lit "x64_config_x64_backend_config")) x64_config_x64_backend_config_v from_wordProg_env_362

/- HOL4: SPTREE_SPT_TYPE NUM riscv_names riscv_config_riscv_names_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_363 init_env)
      (Con (SOME (Short «Bs»))
         [Con (SOME (Short «Bs»))
            [Con (SOME (Short «Bn»))
               [Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 4)]; Con (SOME (Short «Ln»)) []];
                Con (SOME (Short «Ls»)) [Lit (IntLit 27)]]; Lit (IntLit 11);
             Con (SOME (Short «Bs»))
               [Con (SOME (Short «Bs»))
                  [Con (SOME (Short «Ls»)) [Lit (IntLit 2)]; Lit (IntLit 29); Con (SOME (Short «Ln»)) []];
                Lit (IntLit 13); Con (SOME (Short «Ln»)) []]]; Lit (IntLit 1);
          Con (SOME (Short «Bs»))
            [Con (SOME (Short «Bn»))
               [Con (SOME (Short «Bs»))
                  [Con (SOME (Short «Ls»)) [Lit (IntLit 3)]; Lit (IntLit 30); Con (SOME (Short «Ln»)) []];
                Con (SOME (Short «Ln»)) []]; Lit (IntLit 10);
             Con (SOME (Short «Bs»))
               [Con (SOME (Short «Bs»))
                  [Con (SOME (Short «Ls»)) [Lit (IntLit 0)]; Lit (IntLit 28); Con (SOME (Short «Ln»)) []];
                Lit (IntLit 12); Con (SOME (Short «Ln»)) []]]]) (build_state (refs ++ refs') po')
      riscv_config_riscv_names_v ∧
    (no_change_refs
       (Con (SOME (Short «Bs»))
          [Con (SOME (Short «Bs»))
             [Con (SOME (Short «Bn»))
                [Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 4)]; Con (SOME (Short «Ln»)) []];
                 Con (SOME (Short «Ls»)) [Lit (IntLit 27)]]; Lit (IntLit 11);
              Con (SOME (Short «Bs»))
                [Con (SOME (Short «Bs»))
                   [Con (SOME (Short «Ls»)) [Lit (IntLit 2)]; Lit (IntLit 29); Con (SOME (Short «Ln»)) []];
                 Lit (IntLit 13); Con (SOME (Short «Ln»)) []]]; Lit (IntLit 1);
           Con (SOME (Short «Bs»))
             [Con (SOME (Short «Bn»))
                [Con (SOME (Short «Bs»))
                   [Con (SOME (Short «Ls»)) [Lit (IntLit 3)]; Lit (IntLit 30); Con (SOME (Short «Ln»)) []];
                 Con (SOME (Short «Ln»)) []]; Lit (IntLit 10);
              Con (SOME (Short «Bs»))
                [Con (SOME (Short «Bs»))
                   [Con (SOME (Short «Ls»)) [Lit (IntLit 0)]; Lit (IntLit 28); Con (SOME (Short «Ln»)) []];
                 Lit (IntLit 12); Con (SOME (Short «Ln»)) []]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def riscv_config_riscv_names_v : v := (HOL.Aux.specPick fun x => SPTREE_SPT_TYPE NUM riscv_names x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_363 init_env)
          (Con (some («namespace».Short (implode (lit "Bs"))))
            [Con (some («namespace».Short (implode (lit "Bs"))))
                [Con (some («namespace».Short (implode (lit "Bn"))))
                    [Con (some («namespace».Short (implode (lit "Bn"))))
                        [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 4))],
                          Con (some («namespace».Short (implode (lit "Ln")))) []],
                      Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 27))]],
                  Lit (IntLit (int_of_num 11)),
                  Con (some («namespace».Short (implode (lit "Bs"))))
                    [Con (some («namespace».Short (implode (lit "Bs"))))
                        [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 2))],
                          Lit (IntLit (int_of_num 29)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                      Lit (IntLit (int_of_num 13)), Con (some («namespace».Short (implode (lit "Ln")))) []]],
              Lit (IntLit (int_of_num 1)),
              Con (some («namespace».Short (implode (lit "Bs"))))
                [Con (some («namespace».Short (implode (lit "Bn"))))
                    [Con (some («namespace».Short (implode (lit "Bs"))))
                        [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 3))],
                          Lit (IntLit (int_of_num 30)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                      Con (some («namespace».Short (implode (lit "Ln")))) []],
                  Lit (IntLit (int_of_num 10)),
                  Con (some («namespace».Short (implode (lit "Bs"))))
                    [Con (some («namespace».Short (implode (lit "Bs"))))
                        [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 0))],
                          Lit (IntLit (int_of_num 28)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                      Lit (IntLit (int_of_num 12)), Con (some («namespace».Short (implode (lit "Ln")))) []]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Bs"))))
              [Con (some («namespace».Short (implode (lit "Bs"))))
                  [Con (some («namespace».Short (implode (lit "Bn"))))
                      [Con (some («namespace».Short (implode (lit "Bn"))))
                          [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 4))],
                            Con (some («namespace».Short (implode (lit "Ln")))) []],
                        Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 27))]],
                    Lit (IntLit (int_of_num 11)),
                    Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Bs"))))
                          [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 2))],
                            Lit (IntLit (int_of_num 29)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                        Lit (IntLit (int_of_num 13)), Con (some («namespace».Short (implode (lit "Ln")))) []]],
                Lit (IntLit (int_of_num 1)),
                Con (some («namespace».Short (implode (lit "Bs"))))
                  [Con (some («namespace».Short (implode (lit "Bn"))))
                      [Con (some («namespace».Short (implode (lit "Bs"))))
                          [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 3))],
                            Lit (IntLit (int_of_num 30)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                        Con (some («namespace».Short (implode (lit "Ln")))) []],
                    Lit (IntLit (int_of_num 10)),
                    Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Bs"))))
                          [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 0))],
                            Lit (IntLit (int_of_num 28)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                        Lit (IntLit (int_of_num 12)), Con (some («namespace».Short (implode (lit "Ln")))) []]]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_364 = write «riscv_config_riscv_names» riscv_config_riscv_names_v from_wordProg_env_363 -/
def from_wordProg_env_364 : sem_env v :=
  write (implode (lit "riscv_config_riscv_names")) riscv_config_riscv_names_v from_wordProg_env_363

/- HOL4: export_riscv_startup_v =
  Closure (merge_env from_wordProg_env_364 init_env) «v2»
    (Fun «v1»
       (App Opapp
          [App Opapp
             [Var (Short «misc_smartappend»);
              Con (SOME (Short «List»))
                [Con (SOME (Short «::»))
                   [Lit (StrLit «\n»);
                    Con (SOME (Short «::»))
                      [Lit (StrLit «#### Start up code\n»);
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
                                                          «     la      a0,cake_main           # arg1: entry address\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit
                                                          (StrLit
                                                             «     ld      a1,cdecl(cml_heap)     # arg2: first address of heap\n»);
                                                        Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]];
           App Opapp
             [App Opapp
                [Var (Short «misc_smartappend»);
                 Con (SOME (Short «List»))
                   [If (App (Arith Not BoolT) [Var (Short «v1»)])
                      (Con (SOME (Short «::»))
                         [Lit (StrLit «     la      t3,cake_bitmaps\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     sd      t3, 0(a1)              # store bitmap pointer\n»);
                             Con (SOME (Short «[]»)) []]]) (Con (SOME (Short «[]»)) [])]];
              App Opapp
                [App Opapp
                   [Var (Short «misc_smartappend»);
                    Con (SOME (Short «List»))
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «     ld      a2,cdecl(cml_stack)    # arg3: first address of stack\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     ld      a3,cdecl(cml_stackend) # arg4: first address past the stack\n»);
                             Con (SOME (Short «[]»)) []]]]];
                 App Opapp
                   [App Opapp
                      [Var (Short «misc_smartappend»);
                       Con (SOME (Short «List»))
                         [If (Var (Short «v2»))
                            (Con (SOME (Short «::»))
                               [Lit (StrLit «     j       cml_enter\n»); Con (SOME (Short «[]»)) []])
                            (Con (SOME (Short «::»))
                               [Lit (StrLit «     j       cake_main\n»); Con (SOME (Short «[]»)) []])]];
                    Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]])) -/
def export_riscv_startup_v : v :=
  Closure (merge_env from_wordProg_env_364 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "misc_smartappend"))),
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit "\n"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (StrLit (implode (lit "#### Start up code\n"))),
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
                                                                          "     la      a0,cake_main           # arg1: entry address\n"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit
                                                                        (StrLit
                                                                          (implode
                                                                            (lit
                                                                              "     ld      a1,cdecl(cml_heap)     # arg2: first address of heap\n"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]]]]]]]]]]]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                  Con (some («namespace».Short (implode (lit "List"))))
                    [ast.If (App (Arith ast.Not BoolT) [Ident («namespace».Short (implode (lit "v1")))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "     la      t3,cake_bitmaps\n"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit
                                  (StrLit
                                    (implode (lit "     sd      t3, 0(a1)              # store bitmap pointer\n"))),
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
                                    (lit "     ld      a2,cdecl(cml_stack)    # arg3: first address of stack\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit
                                    (StrLit
                                      (implode
                                        (lit
                                          "     ld      a3,cdecl(cml_stackend) # arg4: first address past the stack\n"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                          Con (some («namespace».Short (implode (lit "List"))))
                            [ast.If (Ident («namespace».Short (implode (lit "v2"))))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     j       cml_enter\n"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     j       cake_main\n"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []])]],
                      Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit "\n"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]))

/- HOL4: from_wordProg_env_365 = write «export_riscv_startup» export_riscv_startup_v from_wordProg_env_364 -/
def from_wordProg_env_365 : sem_env v :=
  write (implode (lit "export_riscv_startup")) export_riscv_startup_v from_wordProg_env_364

/- HOL4: export_riscv_ffi_asm_v =
  Recclosure (merge_env from_wordProg_env_365 init_env)
    [(«export_riscv_ffi_asm»,«v3»,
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
                              [Lit (StrLit «     tail cdecl(ffi»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v2»);
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit «)\n»);
                                     Con (SOME (Short «::»))
                                       [Lit (StrLit «     .p2align 4\n»);
                                        Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]]]]];
             App Opapp [Var (Short «export_riscv_ffi_asm»); Var (Short «v1»)]])])] «export_riscv_ffi_asm» -/
def export_riscv_ffi_asm_v : v :=
  Recclosure (merge_env from_wordProg_env_365 init_env)
    [(implode (lit "export_riscv_ffi_asm"), implode (lit "v3"),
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
                                        [Lit (StrLit (implode (lit "     tail cdecl(ffi"))),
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
                    [Ident («namespace».Short (implode (lit "export_riscv_ffi_asm"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "export_riscv_ffi_asm"))

/- HOL4: from_wordProg_env_366 = write «export_riscv_ffi_asm» export_riscv_ffi_asm_v from_wordProg_env_365 -/
def from_wordProg_env_366 : sem_env v :=
  write (implode (lit "export_riscv_ffi_asm")) export_riscv_ffi_asm_v from_wordProg_env_365

/- HOL4: export_riscv_export_func_v =
  Closure (merge_env from_wordProg_env_366 init_env) «v7»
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
                                                       [Lit (StrLit «     la      t0, »);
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
def export_riscv_export_func_v : v :=
  Closure (merge_env from_wordProg_env_366 init_env) (implode (lit "v7"))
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
                                                                      [Lit (StrLit (implode (lit "     la      t0, "))),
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

/- HOL4: from_wordProg_env_367 = write «export_riscv_export_func» export_riscv_export_func_v from_wordProg_env_366 -/
def from_wordProg_env_367 : sem_env v :=
  write (implode (lit "export_riscv_export_func")) export_riscv_export_func_v from_wordProg_env_366

/- HOL4: export_riscv_export_funcs_v =
  Closure (merge_env from_wordProg_env_367 init_env) «v4»
    (Fun «v3»
       (App Opapp
          [App Opapp
             [App Opapp [Var (Short «foldl_1»); Var (Short «export_riscv_export_func»)]; Con (SOME (Short «Nil»)) []];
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
def export_riscv_export_funcs_v : v :=
  Closure (merge_env from_wordProg_env_367 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "foldl_1"))),
                  Ident («namespace».Short (implode (lit "export_riscv_export_func")))],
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

/- HOL4: from_wordProg_env_368 = write «export_riscv_export_funcs» export_riscv_export_funcs_v from_wordProg_env_367 -/
def from_wordProg_env_368 : sem_env v :=
  write (implode (lit "export_riscv_export_funcs")) export_riscv_export_funcs_v from_wordProg_env_367

/- HOL4: export_riscv_riscv_export_v =
  Closure (merge_env from_wordProg_env_368 init_env) «v5»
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
                                                    [App Opapp [Var (Short «export_riscv_startup»); Var (Short «v7»)];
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
                                                             [Var (Short «export_riscv_ffi_asm»);
                                                              App Opapp
                                                                [App Opapp [Var (Short «list_rev»); Var (Short «v5»)];
                                                                 Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit (StrLit «cake_install:\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     tail cdecl(cml_exit)\n»);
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
                                                                                               Con (SOME (Short «[]»))
                                                                                                 []]]]]]]]]]]]]]]])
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
                                                             [Var (Short «export_riscv_ffi_asm»);
                                                              App Opapp
                                                                [App Opapp [Var (Short «list_rev»); Var (Short «v5»)];
                                                                 Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit (StrLit «cake_install:\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     tail cdecl(cml_exit)\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     .p2align 4\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «cake_exit:\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «     tail cdecl(cml_exit)\n»);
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
                                                             [Lit (StrLit «     addi    sp, sp, -104\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     sd      ra, 0(sp)\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     sd      s11, 8(sp)\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «     sd      s10, 16(sp)\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «     sd      s9, 24(sp)\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «     sd      s8, 32(sp)\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «     sd      s7, 40(sp)\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit
                                                                                     (StrLit «     sd      s6, 48(sp)\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit
                                                                                        (StrLit
                                                                                           «     sd      s5, 56(sp)\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit
                                                                                           (StrLit
                                                                                              «     sd      s4, 64(sp)\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit
                                                                                              (StrLit
                                                                                                 «     sd      s3, 72(sp)\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit
                                                                                                 (StrLit
                                                                                                    «     sd      s2, 80(sp)\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit
                                                                                                    (StrLit
                                                                                                       «     sd      s1, 88(sp)\n»);
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit
                                                                                                       (StrLit
                                                                                                          «     sd      s0, 96(sp)\n»);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Lit
                                                                                                          (StrLit
                                                                                                             «     j       cake_main\n»);
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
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
                                                                                                                         «cake_enter:\n»);
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Lit
                                                                                                                         (StrLit
                                                                                                                            «     addi    sp, sp, -104\n»);
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [Lit
                                                                                                                            (StrLit
                                                                                                                               «     sd      ra, 0(sp)\n»);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «::»))
                                                                                                                            [Lit
                                                                                                                               (StrLit
                                                                                                                                  «     sd      s11, 8(sp)\n»);
                                                                                                                             Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «::»))
                                                                                                                               [Lit
                                                                                                                                  (StrLit
                                                                                                                                     «     sd      s10, 16(sp)\n»);
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «::»))
                                                                                                                                  [Lit
                                                                                                                                     (StrLit
                                                                                                                                        «     sd      s9, 24(sp)\n»);
                                                                                                                                   Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «::»))
                                                                                                                                     [Lit
                                                                                                                                        (StrLit
                                                                                                                                           «     sd      s8, 32(sp)\n»);
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «::»))
                                                                                                                                        [Lit
                                                                                                                                           (StrLit
                                                                                                                                              «     sd      s7, 40(sp)\n»);
                                                                                                                                         Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «::»))
                                                                                                                                           [Lit
                                                                                                                                              (StrLit
                                                                                                                                                 «     sd      s6, 48(sp)\n»);
                                                                                                                                            Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «::»))
                                                                                                                                              [Lit
                                                                                                                                                 (StrLit
                                                                                                                                                    «     sd      s5, 56(sp)\n»);
                                                                                                                                               Con
                                                                                                                                                 (SOME
                                                                                                                                                    (Short
                                                                                                                                                       «::»))
                                                                                                                                                 [Lit
                                                                                                                                                    (StrLit
                                                                                                                                                       «     sd      s4, 64(sp)\n»);
                                                                                                                                                  Con
                                                                                                                                                    (SOME
                                                                                                                                                       (Short
                                                                                                                                                          «::»))
                                                                                                                                                    [Lit
                                                                                                                                                       (StrLit
                                                                                                                                                          «     sd      s3, 72(sp)\n»);
                                                                                                                                                     Con
                                                                                                                                                       (SOME
                                                                                                                                                          (Short
                                                                                                                                                             «::»))
                                                                                                                                                       [Lit
                                                                                                                                                          (StrLit
                                                                                                                                                             «     sd      s2, 80(sp)\n»);
                                                                                                                                                        Con
                                                                                                                                                          (SOME
                                                                                                                                                             (Short
                                                                                                                                                                «::»))
                                                                                                                                                          [Lit
                                                                                                                                                             (StrLit
                                                                                                                                                                «     sd      s1, 88(sp)\n»);
                                                                                                                                                           Con
                                                                                                                                                             (SOME
                                                                                                                                                                (Short
                                                                                                                                                                   «::»))
                                                                                                                                                             [Lit
                                                                                                                                                                (StrLit
                                                                                                                                                                   «     sd      s0, 96(sp)\n»);
                                                                                                                                                              Con
                                                                                                                                                                (SOME
                                                                                                                                                                   (Short
                                                                                                                                                                      «::»))
                                                                                                                                                                [Lit
                                                                                                                                                                   (StrLit
                                                                                                                                                                      «     la      t1, can_enter\n»);
                                                                                                                                                                 Con
                                                                                                                                                                   (SOME
                                                                                                                                                                      (Short
                                                                                                                                                                         «::»))
                                                                                                                                                                   [Lit
                                                                                                                                                                      (StrLit
                                                                                                                                                                         «     ld      t2, 0(t1)\n»);
                                                                                                                                                                    Con
                                                                                                                                                                      (SOME
                                                                                                                                                                         (Short
                                                                                                                                                                            «::»))
                                                                                                                                                                      [Lit
                                                                                                                                                                         (StrLit
                                                                                                                                                                            «     beq     t2, zero, cake_err3\n»);
                                                                                                                                                                       Con
                                                                                                                                                                         (SOME
                                                                                                                                                                            (Short
                                                                                                                                                                               «::»))
                                                                                                                                                                         [Lit
                                                                                                                                                                            (StrLit
                                                                                                                                                                               «     sd      zero, 0(t1)\n»);
                                                                                                                                                                          Con
                                                                                                                                                                            (SOME
                                                                                                                                                                               (Short
                                                                                                                                                                                  «::»))
                                                                                                                                                                            [Lit
                                                                                                                                                                               (StrLit
                                                                                                                                                                                  «     la      t1, ret_base\n»);
                                                                                                                                                                             Con
                                                                                                                                                                               (SOME
                                                                                                                                                                                  (Short
                                                                                                                                                                                     «::»))
                                                                                                                                                                               [Lit
                                                                                                                                                                                  (StrLit
                                                                                                                                                                                     «     ld      s10, 0(t1)\n»);
                                                                                                                                                                                Con
                                                                                                                                                                                  (SOME
                                                                                                                                                                                     (Short
                                                                                                                                                                                        «::»))
                                                                                                                                                                                  [Lit
                                                                                                                                                                                     (StrLit
                                                                                                                                                                                        «     la      t1, ret_stack\n»);
                                                                                                                                                                                   Con
                                                                                                                                                                                     (SOME
                                                                                                                                                                                        (Short
                                                                                                                                                                                           «::»))
                                                                                                                                                                                     [Lit
                                                                                                                                                                                        (StrLit
                                                                                                                                                                                           «     ld      s8, 0(t1)\n»);
                                                                                                                                                                                      Con
                                                                                                                                                                                        (SOME
                                                                                                                                                                                           (Short
                                                                                                                                                                                              «::»))
                                                                                                                                                                                        [Lit
                                                                                                                                                                                           (StrLit
                                                                                                                                                                                              «     la      t1, ret_stackend\n»);
                                                                                                                                                                                         Con
                                                                                                                                                                                           (SOME
                                                                                                                                                                                              (Short
                                                                                                                                                                                                 «::»))
                                                                                                                                                                                           [Lit
                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                 «     ld      s9, 0(t1)\n»);
                                                                                                                                                                                            Con
                                                                                                                                                                                              (SOME
                                                                                                                                                                                                 (Short
                                                                                                                                                                                                    «::»))
                                                                                                                                                                                              [Lit
                                                                                                                                                                                                 (StrLit
                                                                                                                                                                                                    «     la      ra, cake_return\n»);
                                                                                                                                                                                               Con
                                                                                                                                                                                                 (SOME
                                                                                                                                                                                                    (Short
                                                                                                                                                                                                       «::»))
                                                                                                                                                                                                 [Lit
                                                                                                                                                                                                    (StrLit
                                                                                                                                                                                                       «     jr      t0\n»);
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
                                                                                                                                                                                                                      «     la      t1, ret_base\n»);
                                                                                                                                                                                                                 Con
                                                                                                                                                                                                                   (SOME
                                                                                                                                                                                                                      (Short
                                                                                                                                                                                                                         «::»))
                                                                                                                                                                                                                   [Lit
                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                         «     sd      s10, 0(t1)\n»);
                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                      (SOME
                                                                                                                                                                                                                         (Short
                                                                                                                                                                                                                            «::»))
                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                         (StrLit
                                                                                                                                                                                                                            «     la      t1, ret_stack\n»);
                                                                                                                                                                                                                       Con
                                                                                                                                                                                                                         (SOME
                                                                                                                                                                                                                            (Short
                                                                                                                                                                                                                               «::»))
                                                                                                                                                                                                                         [Lit
                                                                                                                                                                                                                            (StrLit
                                                                                                                                                                                                                               «     sd      s8, 0(t1)\n»);
                                                                                                                                                                                                                          Con
                                                                                                                                                                                                                            (SOME
                                                                                                                                                                                                                               (Short
                                                                                                                                                                                                                                  «::»))
                                                                                                                                                                                                                            [Lit
                                                                                                                                                                                                                               (StrLit
                                                                                                                                                                                                                                  «     la      t1, ret_stackend\n»);
                                                                                                                                                                                                                             Con
                                                                                                                                                                                                                               (SOME
                                                                                                                                                                                                                                  (Short
                                                                                                                                                                                                                                     «::»))
                                                                                                                                                                                                                               [Lit
                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                     «     sd      s9, 0(t1)\n»);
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
                                                                                                                                                                                                                                              «     la      t1, can_enter\n»);
                                                                                                                                                                                                                                         Con
                                                                                                                                                                                                                                           (SOME
                                                                                                                                                                                                                                              (Short
                                                                                                                                                                                                                                                 «::»))
                                                                                                                                                                                                                                           [Lit
                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                 «     li      t2, 1\n»);
                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                              (SOME
                                                                                                                                                                                                                                                 (Short
                                                                                                                                                                                                                                                    «::»))
                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                 (StrLit
                                                                                                                                                                                                                                                    «     sd      t2, 0(t1)\n»);
                                                                                                                                                                                                                                               Con
                                                                                                                                                                                                                                                 (SOME
                                                                                                                                                                                                                                                    (Short
                                                                                                                                                                                                                                                       «::»))
                                                                                                                                                                                                                                                 [Lit
                                                                                                                                                                                                                                                    (StrLit
                                                                                                                                                                                                                                                       «     ld      s0, 96(sp)\n»);
                                                                                                                                                                                                                                                  Con
                                                                                                                                                                                                                                                    (SOME
                                                                                                                                                                                                                                                       (Short
                                                                                                                                                                                                                                                          «::»))
                                                                                                                                                                                                                                                    [Lit
                                                                                                                                                                                                                                                       (StrLit
                                                                                                                                                                                                                                                          «     ld      s1, 88(sp)\n»);
                                                                                                                                                                                                                                                     Con
                                                                                                                                                                                                                                                       (SOME
                                                                                                                                                                                                                                                          (Short
                                                                                                                                                                                                                                                             «::»))
                                                                                                                                                                                                                                                       [Lit
                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                             «     ld      s2, 80(sp)\n»);
                                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                                          (SOME
                                                                                                                                                                                                                                                             (Short
                                                                                                                                                                                                                                                                «::»))
                                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                                             (StrLit
                                                                                                                                                                                                                                                                «     ld      s3, 72(sp)\n»);
                                                                                                                                                                                                                                                           Con
                                                                                                                                                                                                                                                             (SOME
                                                                                                                                                                                                                                                                (Short
                                                                                                                                                                                                                                                                   «::»))
                                                                                                                                                                                                                                                             [Lit
                                                                                                                                                                                                                                                                (StrLit
                                                                                                                                                                                                                                                                   «     ld      s4, 64(sp)\n»);
                                                                                                                                                                                                                                                              Con
                                                                                                                                                                                                                                                                (SOME
                                                                                                                                                                                                                                                                   (Short
                                                                                                                                                                                                                                                                      «::»))
                                                                                                                                                                                                                                                                [Lit
                                                                                                                                                                                                                                                                   (StrLit
                                                                                                                                                                                                                                                                      «     ld      s5, 56(sp)\n»);
                                                                                                                                                                                                                                                                 Con
                                                                                                                                                                                                                                                                   (SOME
                                                                                                                                                                                                                                                                      (Short
                                                                                                                                                                                                                                                                         «::»))
                                                                                                                                                                                                                                                                   [Lit
                                                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                                                         «     ld      s6, 48(sp)\n»);
                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                      (SOME
                                                                                                                                                                                                                                                                         (Short
                                                                                                                                                                                                                                                                            «::»))
                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                         (StrLit
                                                                                                                                                                                                                                                                            «     ld      s7, 40(sp)\n»);
                                                                                                                                                                                                                                                                       Con
                                                                                                                                                                                                                                                                         (SOME
                                                                                                                                                                                                                                                                            (Short
                                                                                                                                                                                                                                                                               «::»))
                                                                                                                                                                                                                                                                         [Lit
                                                                                                                                                                                                                                                                            (StrLit
                                                                                                                                                                                                                                                                               «     ld      s8, 32(sp)\n»);
                                                                                                                                                                                                                                                                          Con
                                                                                                                                                                                                                                                                            (SOME
                                                                                                                                                                                                                                                                               (Short
                                                                                                                                                                                                                                                                                  «::»))
                                                                                                                                                                                                                                                                            [Lit
                                                                                                                                                                                                                                                                               (StrLit
                                                                                                                                                                                                                                                                                  «     ld      s9, 24(sp)\n»);
                                                                                                                                                                                                                                                                             Con
                                                                                                                                                                                                                                                                               (SOME
                                                                                                                                                                                                                                                                                  (Short
                                                                                                                                                                                                                                                                                     «::»))
                                                                                                                                                                                                                                                                               [Lit
                                                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                                                     «     ld      s10, 16(sp)\n»);
                                                                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                                                                  (SOME
                                                                                                                                                                                                                                                                                     (Short
                                                                                                                                                                                                                                                                                        «::»))
                                                                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                                                                     (StrLit
                                                                                                                                                                                                                                                                                        «     ld      s11, 8(sp)\n»);
                                                                                                                                                                                                                                                                                   Con
                                                                                                                                                                                                                                                                                     (SOME
                                                                                                                                                                                                                                                                                        (Short
                                                                                                                                                                                                                                                                                           «::»))
                                                                                                                                                                                                                                                                                     [Lit
                                                                                                                                                                                                                                                                                        (StrLit
                                                                                                                                                                                                                                                                                           «     ld      ra, 0(sp)\n»);
                                                                                                                                                                                                                                                                                      Con
                                                                                                                                                                                                                                                                                        (SOME
                                                                                                                                                                                                                                                                                           (Short
                                                                                                                                                                                                                                                                                              «::»))
                                                                                                                                                                                                                                                                                        [Lit
                                                                                                                                                                                                                                                                                           (StrLit
                                                                                                                                                                                                                                                                                              «     addi    sp, sp, 104\n»);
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
                                                                                                                                                                                                                                                                                                                «     li      a0, 3\n»);
                                                                                                                                                                                                                                                                                                           Con
                                                                                                                                                                                                                                                                                                             (SOME
                                                                                                                                                                                                                                                                                                                (Short
                                                                                                                                                                                                                                                                                                                   «::»))
                                                                                                                                                                                                                                                                                                             [Lit
                                                                                                                                                                                                                                                                                                                (StrLit
                                                                                                                                                                                                                                                                                                                   «     j       cdecl(cml_err)\n»);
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
                                                                                                                                                                                                                                                                                                                      []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
                                            App Opapp
                                              [App Opapp [Var (Short «export_riscv_export_funcs»); Var (Short «v1»)];
                                               Var (Short «v4»)]])
                                        (Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []])]]]])))))))) -/
def export_riscv_riscv_export_v : v :=
  Closure (merge_env from_wordProg_env_368 init_env) (implode (lit "v5"))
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
                                                            («namespace».Short (implode (lit "export_riscv_startup"))),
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
                                                                    (implode (lit "export_riscv_ffi_asm"))),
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
                                                                        (implode (lit "     tail cdecl(cml_exit)\n"))),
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
                                                                    (implode (lit "export_riscv_ffi_asm"))),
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
                                                                        (implode (lit "     tail cdecl(cml_exit)\n"))),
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
                                                                                            "     tail cdecl(cml_exit)\n"))),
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
                                                                    (implode (lit "     addi    sp, sp, -104\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode (lit "     sd      ra, 0(sp)\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode
                                                                              (lit "     sd      s11, 8(sp)\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode
                                                                                  (lit "     sd      s10, 16(sp)\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit
                                                                                        "     sd      s9, 24(sp)\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "     sd      s8, 32(sp)\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     sd      s7, 40(sp)\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "     sd      s6, 48(sp)\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "     sd      s5, 56(sp)\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "     sd      s4, 64(sp)\n"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "     sd      s3, 72(sp)\n"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Lit
                                                                                                              (StrLit
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "     sd      s2, 80(sp)\n"))),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Lit
                                                                                                                  (StrLit
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "     sd      s1, 88(sp)\n"))),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Lit
                                                                                                                      (StrLit
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "     sd      s0, 96(sp)\n"))),
                                                                                                                    Con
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
                                                                                                                                                    "     addi    sp, sp, -104\n"))),
                                                                                                                                            Con
                                                                                                                                              (some
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "::"))))
                                                                                                                                              [Lit
                                                                                                                                                  (StrLit
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "     sd      ra, 0(sp)\n"))),
                                                                                                                                                Con
                                                                                                                                                  (some
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "::"))))
                                                                                                                                                  [Lit
                                                                                                                                                      (StrLit
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "     sd      s11, 8(sp)\n"))),
                                                                                                                                                    Con
                                                                                                                                                      (some
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "::"))))
                                                                                                                                                      [Lit
                                                                                                                                                          (StrLit
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "     sd      s10, 16(sp)\n"))),
                                                                                                                                                        Con
                                                                                                                                                          (some
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "::"))))
                                                                                                                                                          [Lit
                                                                                                                                                              (StrLit
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "     sd      s9, 24(sp)\n"))),
                                                                                                                                                            Con
                                                                                                                                                              (some
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "::"))))
                                                                                                                                                              [Lit
                                                                                                                                                                  (StrLit
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "     sd      s8, 32(sp)\n"))),
                                                                                                                                                                Con
                                                                                                                                                                  (some
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "::"))))
                                                                                                                                                                  [Lit
                                                                                                                                                                      (StrLit
                                                                                                                                                                        (implode
                                                                                                                                                                          (lit
                                                                                                                                                                            "     sd      s7, 40(sp)\n"))),
                                                                                                                                                                    Con
                                                                                                                                                                      (some
                                                                                                                                                                        («namespace».Short
                                                                                                                                                                          (implode
                                                                                                                                                                            (lit
                                                                                                                                                                              "::"))))
                                                                                                                                                                      [Lit
                                                                                                                                                                          (StrLit
                                                                                                                                                                            (implode
                                                                                                                                                                              (lit
                                                                                                                                                                                "     sd      s6, 48(sp)\n"))),
                                                                                                                                                                        Con
                                                                                                                                                                          (some
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "::"))))
                                                                                                                                                                          [Lit
                                                                                                                                                                              (StrLit
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "     sd      s5, 56(sp)\n"))),
                                                                                                                                                                            Con
                                                                                                                                                                              (some
                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                  (implode
                                                                                                                                                                                    (lit
                                                                                                                                                                                      "::"))))
                                                                                                                                                                              [Lit
                                                                                                                                                                                  (StrLit
                                                                                                                                                                                    (implode
                                                                                                                                                                                      (lit
                                                                                                                                                                                        "     sd      s4, 64(sp)\n"))),
                                                                                                                                                                                Con
                                                                                                                                                                                  (some
                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                      (implode
                                                                                                                                                                                        (lit
                                                                                                                                                                                          "::"))))
                                                                                                                                                                                  [Lit
                                                                                                                                                                                      (StrLit
                                                                                                                                                                                        (implode
                                                                                                                                                                                          (lit
                                                                                                                                                                                            "     sd      s3, 72(sp)\n"))),
                                                                                                                                                                                    Con
                                                                                                                                                                                      (some
                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                          (implode
                                                                                                                                                                                            (lit
                                                                                                                                                                                              "::"))))
                                                                                                                                                                                      [Lit
                                                                                                                                                                                          (StrLit
                                                                                                                                                                                            (implode
                                                                                                                                                                                              (lit
                                                                                                                                                                                                "     sd      s2, 80(sp)\n"))),
                                                                                                                                                                                        Con
                                                                                                                                                                                          (some
                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                              (implode
                                                                                                                                                                                                (lit
                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                          [Lit
                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                (implode
                                                                                                                                                                                                  (lit
                                                                                                                                                                                                    "     sd      s1, 88(sp)\n"))),
                                                                                                                                                                                            Con
                                                                                                                                                                                              (some
                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                  (implode
                                                                                                                                                                                                    (lit
                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                              [Lit
                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                    (implode
                                                                                                                                                                                                      (lit
                                                                                                                                                                                                        "     sd      s0, 96(sp)\n"))),
                                                                                                                                                                                                Con
                                                                                                                                                                                                  (some
                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                      (implode
                                                                                                                                                                                                        (lit
                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                        (implode
                                                                                                                                                                                                          (lit
                                                                                                                                                                                                            "     la      t1, can_enter\n"))),
                                                                                                                                                                                                    Con
                                                                                                                                                                                                      (some
                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                          (implode
                                                                                                                                                                                                            (lit
                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                            (implode
                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                "     ld      t2, 0(t1)\n"))),
                                                                                                                                                                                                        Con
                                                                                                                                                                                                          (some
                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                    "     beq     t2, zero, cake_err3\n"))),
                                                                                                                                                                                                            Con
                                                                                                                                                                                                              (some
                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                        "     sd      zero, 0(t1)\n"))),
                                                                                                                                                                                                                Con
                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                            "     la      t1, ret_base\n"))),
                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                "     ld      s10, 0(t1)\n"))),
                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                    "     la      t1, ret_stack\n"))),
                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                        "     ld      s8, 0(t1)\n"))),
                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                            "     la      t1, ret_stackend\n"))),
                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                "     ld      s9, 0(t1)\n"))),
                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                                    "     la      ra, cake_return\n"))),
                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                                        "     jr      t0\n"))),
                                                                                                                                                                                                                                                Con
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
                                                                                                                                                                                                                                                                            "     la      t1, ret_base\n"))),
                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                                                "     sd      s10, 0(t1)\n"))),
                                                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                                                                    "     la      t1, ret_stack\n"))),
                                                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                                                                        "     sd      s8, 0(t1)\n"))),
                                                                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                                                                            "     la      t1, ret_stackend\n"))),
                                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                                                                "     sd      s9, 0(t1)\n"))),
                                                                                                                                                                                                                                                                                        Con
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
                                                                                                                                                                                                                                                                                                            "     la      t1, can_enter\n"))),
                                                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                                                                                "     li      t2, 1\n"))),
                                                                                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                                                                                                    "     sd      t2, 0(t1)\n"))),
                                                                                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                                                                                                        "     ld      s0, 96(sp)\n"))),
                                                                                                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                                                                                                            "     ld      s1, 88(sp)\n"))),
                                                                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                                                                                                "     ld      s2, 80(sp)\n"))),
                                                                                                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                                                                                                                    "     ld      s3, 72(sp)\n"))),
                                                                                                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                                                                                                                        "     ld      s4, 64(sp)\n"))),
                                                                                                                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                                                                                                                            "     ld      s5, 56(sp)\n"))),
                                                                                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                                                                                                                "     ld      s6, 48(sp)\n"))),
                                                                                                                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                                                                                                                                    "     ld      s7, 40(sp)\n"))),
                                                                                                                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                                                                                                                                        "     ld      s8, 32(sp)\n"))),
                                                                                                                                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                                                                                                                                            "     ld      s9, 24(sp)\n"))),
                                                                                                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                                                                                                                                "     ld      s10, 16(sp)\n"))),
                                                                                                                                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                                                                                                                                                    "     ld      s11, 8(sp)\n"))),
                                                                                                                                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                                                                                                                                                        "     ld      ra, 0(sp)\n"))),
                                                                                                                                                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                                                                                                                                                            "     addi    sp, sp, 104\n"))),
                                                                                                                                                                                                                                                                                                                                                                    Con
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
                                                                                                                                                                                                                                                                                                                                                                                                    "     li      a0, 3\n"))),
                                                                                                                                                                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                                                                                                                                                                                        "     j       cdecl(cml_err)\n"))),
                                                                                                                                                                                                                                                                                                                                                                                                Con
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
                                                                                                                                                                                                                                                                                                                                                                                                          []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "export_riscv_export_funcs"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            Ident («namespace».Short (implode (lit "v4")))]])
                                    (Con (some («namespace».Short (implode (lit "List"))))
                                      [Con (some («namespace».Short (implode (lit "[]")))) []])]]]]))))))))

/- HOL4: from_wordProg_env_369 = write «export_riscv_riscv_export» export_riscv_riscv_export_v from_wordProg_env_368 -/
def from_wordProg_env_369 : sem_env v :=
  write (implode (lit "export_riscv_riscv_export")) export_riscv_riscv_export_v from_wordProg_env_368

/- HOL4: BACKEND_CONFIG_TYPE riscv_backend_config riscv_config_riscv_backend_config_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_369 init_env)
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
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con (SOME (Long «from_labProg» (Short «Simple»))) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Lit (IntLit 3); Con (SOME (Short «[]»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Lit (IntLit 0); Con (SOME (Short «Ln»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
            [Var (Short «riscv_config_riscv_names»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
            [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
             Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)]; Con (SOME (Short «[]»)) [];
          Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) (build_state (refs ++ refs') po')
      riscv_config_riscv_backend_config_v ∧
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
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con (SOME (Long «from_labProg» (Short «Simple»))) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Lit (IntLit 3); Con (SOME (Short «[]»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Lit (IntLit 0); Con (SOME (Short «Ln»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
             [Var (Short «riscv_config_riscv_names»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
             [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
              Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)];
           Con (SOME (Short «[]»)) []; Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def riscv_config_riscv_backend_config_v : v := (HOL.Aux.specPick fun x => BACKEND_CONFIG_TYPE riscv_backend_config x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_369 init_env)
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
                [Lit (IntLit (int_of_num 3)), Con (some («namespace».Short (implode (lit "[]")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_8")))))
                [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_9")))))
                [Ident («namespace».Short (implode (lit "riscv_config_riscv_names"))),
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
                  [Lit (IntLit (int_of_num 3)), Con (some («namespace».Short (implode (lit "[]")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_8")))))
                  [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_9")))))
                  [Ident («namespace».Short (implode (lit "riscv_config_riscv_names"))),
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

/- HOL4: from_wordProg_env_370 =
  write «riscv_config_riscv_backend_config» riscv_config_riscv_backend_config_v from_wordProg_env_369 -/
def from_wordProg_env_370 : sem_env v :=
  write (implode (lit "riscv_config_riscv_backend_config")) riscv_config_riscv_backend_config_v from_wordProg_env_369

/- HOL4: SPTREE_SPT_TYPE NUM mips_names mips_config_mips_names_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_370 init_env)
      (Con (SOME (Short «Bs»))
         [Con (SOME (Short «Bs»))
            [Con (SOME (Short «Ls»)) [Lit (IntLit 3)]; Lit (IntLit 5);
             Con (SOME (Short «Bs»))
               [Con (SOME (Short «Ln»)) []; Lit (IntLit 7);
                Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 0)]; Con (SOME (Short «Ln»)) []]]];
          Lit (IntLit 31);
          Con (SOME (Short «Bs»))
            [Con (SOME (Short «Ls»)) [Lit (IntLit 24)]; Lit (IntLit 4);
             Con (SOME (Short «Bs»))
               [Con (SOME (Short «Ln»)) []; Lit (IntLit 6);
                Con (SOME (Short «Bs»))
                  [Con (SOME (Short «Ln»)) []; Lit (IntLit 2);
                   Con (SOME (Short «Bn»)) [Con (SOME (Short «Ln»)) []; Con (SOME (Short «Ls»)) [Lit (IntLit 1)]]]]]])
      (build_state (refs ++ refs') po') mips_config_mips_names_v ∧
    (no_change_refs
       (Con (SOME (Short «Bs»))
          [Con (SOME (Short «Bs»))
             [Con (SOME (Short «Ls»)) [Lit (IntLit 3)]; Lit (IntLit 5);
              Con (SOME (Short «Bs»))
                [Con (SOME (Short «Ln»)) []; Lit (IntLit 7);
                 Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 0)]; Con (SOME (Short «Ln»)) []]]];
           Lit (IntLit 31);
           Con (SOME (Short «Bs»))
             [Con (SOME (Short «Ls»)) [Lit (IntLit 24)]; Lit (IntLit 4);
              Con (SOME (Short «Bs»))
                [Con (SOME (Short «Ln»)) []; Lit (IntLit 6);
                 Con (SOME (Short «Bs»))
                   [Con (SOME (Short «Ln»)) []; Lit (IntLit 2);
                    Con (SOME (Short «Bn»)) [Con (SOME (Short «Ln»)) []; Con (SOME (Short «Ls»)) [Lit (IntLit 1)]]]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def mips_config_mips_names_v : v := (HOL.Aux.specPick fun x => SPTREE_SPT_TYPE NUM mips_names x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_370 init_env)
          (Con (some («namespace».Short (implode (lit "Bs"))))
            [Con (some («namespace».Short (implode (lit "Bs"))))
                [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 3))],
                  Lit (IntLit (int_of_num 5)),
                  Con (some («namespace».Short (implode (lit "Bs"))))
                    [Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 7)),
                      Con (some («namespace».Short (implode (lit "Bn"))))
                        [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "Ln")))) []]]],
              Lit (IntLit (int_of_num 31)),
              Con (some («namespace».Short (implode (lit "Bs"))))
                [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 24))],
                  Lit (IntLit (int_of_num 4)),
                  Con (some («namespace».Short (implode (lit "Bs"))))
                    [Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 6)),
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 2)),
                          Con (some («namespace».Short (implode (lit "Bn"))))
                            [Con (some («namespace».Short (implode (lit "Ln")))) [],
                              Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 1))]]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Bs"))))
              [Con (some («namespace».Short (implode (lit "Bs"))))
                  [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 3))],
                    Lit (IntLit (int_of_num 5)),
                    Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 7)),
                        Con (some («namespace».Short (implode (lit "Bn"))))
                          [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "Ln")))) []]]],
                Lit (IntLit (int_of_num 31)),
                Con (some («namespace».Short (implode (lit "Bs"))))
                  [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 24))],
                    Lit (IntLit (int_of_num 4)),
                    Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 6)),
                        Con (some («namespace».Short (implode (lit "Bs"))))
                          [Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 2)),
                            Con (some («namespace».Short (implode (lit "Bn"))))
                              [Con (some («namespace».Short (implode (lit "Ln")))) [],
                                Con (some («namespace».Short (implode (lit "Ls"))))
                                  [Lit (IntLit (int_of_num 1))]]]]]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_371 = write «mips_config_mips_names» mips_config_mips_names_v from_wordProg_env_370 -/
def from_wordProg_env_371 : sem_env v :=
  write (implode (lit "mips_config_mips_names")) mips_config_mips_names_v from_wordProg_env_370

/- HOL4: export_mips_startup_v =
  Closure (merge_env from_wordProg_env_371 init_env) «v2»
    (Fun «v1»
       (App Opapp
          [App Opapp
             [Var (Short «misc_smartappend»);
              Con (SOME (Short «List»))
                [Con (SOME (Short «::»))
                   [Lit (StrLit «\n»);
                    Con (SOME (Short «::»))
                      [Lit (StrLit «#### Start up code\n»);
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
                                                       «     dla     $a0,cake_main           # arg1: entry address\n»);
                                                  Con (SOME (Short «::»))
                                                    [Lit
                                                       (StrLit
                                                          «     ld      $a1,cdecl(cml_heap)     # arg2: first address of heap\n»);
                                                     Con (SOME (Short «[]»)) []]]]]]]]]]]]]]];
           App Opapp
             [App Opapp
                [Var (Short «misc_smartappend»);
                 Con (SOME (Short «List»))
                   [If (App (Arith Not BoolT) [Var (Short «v1»)])
                      (Con (SOME (Short «::»))
                         [Lit (StrLit «     dla     $t0,cake_bitmaps\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     sd      $t0, 0($a1)             # store bitmap pointer\n»);
                             Con (SOME (Short «[]»)) []]]) (Con (SOME (Short «[]»)) [])]];
              App Opapp
                [App Opapp
                   [Var (Short «misc_smartappend»);
                    Con (SOME (Short «List»))
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «     ld      $a2,cdecl(cml_stack)    # arg3: first address of stack\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     ld      $a3,cdecl(cml_stackend) # arg4: first address past the stack\n»);
                             Con (SOME (Short «[]»)) []]]]];
                 App Opapp
                   [App Opapp
                      [Var (Short «misc_smartappend»);
                       Con (SOME (Short «List»))
                         [If (Var (Short «v2»))
                            (Con (SOME (Short «::»))
                               [Lit (StrLit «     j       cml_enter\n»); Con (SOME (Short «[]»)) []])
                            (Con (SOME (Short «::»))
                               [Lit (StrLit «     j       cake_main\n»); Con (SOME (Short «[]»)) []])]];
                    Con (SOME (Short «List»))
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «     nop\n»);
                          Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]])) -/
def export_mips_startup_v : v :=
  Closure (merge_env from_wordProg_env_371 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "misc_smartappend"))),
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit "\n"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (StrLit (implode (lit "#### Start up code\n"))),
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
                                                    [Lit (StrLit (implode (lit "     .type   cml_main, function\n"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (StrLit (implode (lit "cdecl(cml_main):\n"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit
                                                                (StrLit
                                                                  (implode
                                                                    (lit
                                                                      "     dla     $a0,cake_main           # arg1: entry address\n"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit
                                                                    (StrLit
                                                                      (implode
                                                                        (lit
                                                                          "     ld      $a1,cdecl(cml_heap)     # arg2: first address of heap\n"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]]]]]]]]]]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                  Con (some («namespace».Short (implode (lit "List"))))
                    [ast.If (App (Arith ast.Not BoolT) [Ident («namespace».Short (implode (lit "v1")))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "     dla     $t0,cake_bitmaps\n"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit
                                  (StrLit
                                    (implode (lit "     sd      $t0, 0($a1)             # store bitmap pointer\n"))),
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
                                    (lit "     ld      $a2,cdecl(cml_stack)    # arg3: first address of stack\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit
                                    (StrLit
                                      (implode
                                        (lit
                                          "     ld      $a3,cdecl(cml_stackend) # arg4: first address past the stack\n"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                          Con (some («namespace».Short (implode (lit "List"))))
                            [ast.If (Ident («namespace».Short (implode (lit "v2"))))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     j       cml_enter\n"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     j       cake_main\n"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []])]],
                      Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit "     nop\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "\n"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]))

/- HOL4: from_wordProg_env_372 = write «export_mips_startup» export_mips_startup_v from_wordProg_env_371 -/
def from_wordProg_env_372 : sem_env v :=
  write (implode (lit "export_mips_startup")) export_mips_startup_v from_wordProg_env_371

/- HOL4: export_mips_ffi_asm_v =
  Recclosure (merge_env from_wordProg_env_372 init_env)
    [(«export_mips_ffi_asm»,«v3»,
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
                              [Lit (StrLit «     dla    $t9,cdecl(ffi»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v2»);
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit «)\n»);
                                     Con (SOME (Short «::»))
                                       [Lit (StrLit «     jr     $t9\n»);
                                        Con (SOME (Short «::»))
                                          [Lit (StrLit «     .p2align 4\n»);
                                           Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]]]]]];
             App Opapp [Var (Short «export_mips_ffi_asm»); Var (Short «v1»)]])])] «export_mips_ffi_asm» -/
def export_mips_ffi_asm_v : v :=
  Recclosure (merge_env from_wordProg_env_372 init_env)
    [(implode (lit "export_mips_ffi_asm"), implode (lit "v3"),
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
                                        [Lit (StrLit (implode (lit "     dla    $t9,cdecl(ffi"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (StrLit (implode (lit ")\n"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (StrLit (implode (lit "     jr     $t9\n"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (StrLit (implode (lit "     .p2align 4\n"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (StrLit (implode (lit "\n"))),
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]]]]]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "export_mips_ffi_asm"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "export_mips_ffi_asm"))

/- HOL4: from_wordProg_env_373 = write «export_mips_ffi_asm» export_mips_ffi_asm_v from_wordProg_env_372 -/
def from_wordProg_env_373 : sem_env v :=
  write (implode (lit "export_mips_ffi_asm")) export_mips_ffi_asm_v from_wordProg_env_372

end from_wordProg
