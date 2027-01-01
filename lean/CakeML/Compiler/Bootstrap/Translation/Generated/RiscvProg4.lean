import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg3
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace riscvProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open arm8Prog (arm8Prog_env_71)
open asm (AddCarry AddOverflow Addr Binop Call Const Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Skip Store Store16 Store32 Store8 SubOverflow addr asm asm_config binop cmp inst memop reg_imm)
open ast (Andalso App Asr BoolT Compare Con Equality FromTo Fun Ident If IntLit IntT Leq Let ListAppend Lit Log Lsl Lsr Lt Mat Opapp Orelse Pcon Pvar Ror StrLit W64 W8 Word64 Word8 WordT exp lop op opb pat prim_type shift test word_size)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (empty_env eval_rel init_env merge_env write write_mod)
open ml_translator (LIST_TYPE WORD build_state no_change_refs)
open mlstring (implode mlstring)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open riscv_target (riscv_config riscv_enc)
open semanticPrimitives (Closure Conv ExnStamp Litv Refv TypeStamp W8array sem_env stamp state store_v v)

/- HOL4: riscv_enc_arith_lsl_imm_v =
  Closure (merge_env riscvProg_env_38 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 19w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                       Lit (Word8 16w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [Let (SOME «k») (Var (Short «v3»))
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                    (Var (Short «k»)))]; Lit (Word8 2w)]; Lit (Word8 2w)];
                                      Lit (Word8 2w)]; Lit (Word8 60w)]; Lit (Word8 2w)]; Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 3w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [Let (SOME «k») (Var (Short «v3»))
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                 (Var (Short «k»)))]; Lit (Word8 2w)]; Lit (Word8 6w)]; Lit (Word8 2w)];
                                Lit (Word8 12w)]; Lit (Word8 2w)]]; Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_lsl_imm_v : v :=
  Closure (merge_env riscvProg_env_38 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 19))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 16))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Let (some (implode (lit "k")))
                                                          (Ident («namespace».Short (implode (lit "v3"))))
                                                          (If
                                                            (App (ast.Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "k"))),
                                                                Lit (IntLit (int_of_num 0))])
                                                            (App (ast.Arith ast.Sub IntT)
                                                              [Lit (IntLit (int_of_num 0)),
                                                                Ident («namespace».Short (implode (lit "k")))])
                                                            (Ident («namespace».Short (implode (lit "k")))))],
                                                    Lit (Word8 (n2w 2))],
                                                Lit (Word8 (n2w 2))],
                                            Lit (Word8 (n2w 2))],
                                        Lit (Word8 (n2w 60))],
                                    Lit (Word8 (n2w 2))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 3)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Let (some (implode (lit "k")))
                                                      (Ident («namespace».Short (implode (lit "v3"))))
                                                      (If
                                                        (App (ast.Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (App (ast.Arith ast.Sub IntT)
                                                          [Lit (IntLit (int_of_num 0)),
                                                            Ident («namespace».Short (implode (lit "k")))])
                                                        (Ident («namespace».Short (implode (lit "k")))))],
                                                Lit (Word8 (n2w 2))],
                                            Lit (Word8 (n2w 6))],
                                        Lit (Word8 (n2w 2))],
                                    Lit (Word8 (n2w 12))],
                                Lit (Word8 (n2w 2))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_39 = write «riscv_enc_arith_lsl_imm» riscv_enc_arith_lsl_imm_v riscvProg_env_38 -/
def riscvProg_env_39 : sem_env v :=
  write (implode (lit "riscv_enc_arith_lsl_imm")) riscv_enc_arith_lsl_imm_v riscvProg_env_38

/- HOL4: riscv_enc_arith_ror_reg_v =
  Closure (merge_env riscvProg_env_39 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [Lit (Word8 147w);
              Con (SOME (Short «::»))
                [Lit (Word8 111w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 4w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 179w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 143w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 240w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]; Lit (Word8 4w)]]; Lit (Word8 15w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 1w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                                      Lit (Word8 64w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 179w);
                                      Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 128w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
                                            Lit (Word8 31w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 15w);
                                                  App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                        Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 240w)];
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 1w);
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 128w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith And (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)];
                                                              Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith Or (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [Lit (Word8 128w);
                                                           App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
                                                        App (Arith Or (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [Lit (Word8 15w);
                                                              App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 120w)]; Lit (Word8 3w)]];
                                                           Lit (Word8 80w)]];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith Or (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [Lit (Word8 240w);
                                                              App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith And (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v3»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 120w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 4w)]];
                                                           App (Arith And (WordT W8))
                                                             [Lit (Word8 15w);
                                                              App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 120w)]; Lit (Word8 3w)]]];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith And (WordT W8))
                                                             [Lit (Word8 1w);
                                                              App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v3»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 7w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 8w)]; Lit (Word8 3w)]];
                                                           Con (SOME (Short «::»))
                                                             [App (Arith Or (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 128w);
                                                                    App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (Arith (Shift Lsr) (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v1»)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 8w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 7w)]];
                                                                 Lit (Word8 51w)];
                                                              Con (SOME (Short «::»))
                                                                [App (Arith Or (WordT W8))
                                                                   [App (Arith And (WordT W8))
                                                                      [Lit (Word8 128w);
                                                                       App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith And (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (Arith (Shift Lsr) (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v1»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 8w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 7w)]];
                                                                    App (Arith Or (WordT W8))
                                                                      [App (Arith And (WordT W8))
                                                                         [Lit (Word8 15w);
                                                                          App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith And (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (Arith (Shift Lsr) (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v1»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 120w)]; Lit (Word8 3w)]];
                                                                       Lit (Word8 96w)]];
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith And (WordT W8))
                                                                         [Lit (Word8 15w);
                                                                          App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith And (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (Arith (Shift Lsr) (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v1»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 120w)]; Lit (Word8 3w)]];
                                                                       Lit (Word8 240w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 1w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]))) -/
def riscv_enc_arith_ror_reg_v : v :=
  Closure (merge_env riscvProg_env_39 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 147)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 111)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 4)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 179)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 143)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith ast.Or (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [Lit (Word8 (n2w 240)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 120))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 4))]],
                                        Lit (Word8 (n2w 15))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [Lit (Word8 (n2w 1)),
                                                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 7))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 8))],
                                                    Lit (Word8 (n2w 3))]],
                                            Lit (Word8 (n2w 64))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 179)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith ast.Or (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [Lit (Word8 (n2w 128)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 8))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 7))]],
                                                    Lit (Word8 (n2w 31))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith ast.Or (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [Lit (Word8 (n2w 15)),
                                                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 4))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 120))],
                                                                Lit (Word8 (n2w 3))]],
                                                        Lit (Word8 (n2w 240))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 1)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [App (ast.Arith ast.Or (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [Lit (Word8 (n2w 128)),
                                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith ast.And (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v1")))],
                                                                                            Lit (Word8 (n2w 3))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Lit (Word8 (n2w 3))],
                                                                                Lit (Word8 (n2w 8))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 7))]],
                                                                Lit (Word8 (n2w 51))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App (ast.Arith ast.Or (WordT W8))
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [Lit (Word8 (n2w 128)),
                                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                              [App (ast.Arith ast.And (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsr)
                                                                                            (WordT W8))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsl)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W8))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2")))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 3))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Lit (Word8 (n2w 8))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 7))]],
                                                                    App (ast.Arith ast.Or (WordT W8))
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [Lit (Word8 (n2w 15)),
                                                                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                              [App (ast.Arith ast.And (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsr)
                                                                                            (WordT W8))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsl)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W8))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v1")))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 4))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Lit (Word8 (n2w 120))],
                                                                                Lit (Word8 (n2w 3))]],
                                                                        Lit (Word8 (n2w 80))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App (ast.Arith ast.Or (WordT W8))
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [Lit (Word8 (n2w 240)),
                                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsl)
                                                                                                    (WordT W8))
                                                                                                  [App
                                                                                                      (FromTo IntT
                                                                                                        (WordT W8))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v3")))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 3))],
                                                                                        Lit (Word8 (n2w 120))],
                                                                                    Lit (Word8 (n2w 3))],
                                                                                Lit (Word8 (n2w 4))]],
                                                                        App (ast.Arith ast.And (WordT W8))
                                                                          [Lit (Word8 (n2w 15)),
                                                                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                              [App (ast.Arith ast.And (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsr)
                                                                                            (WordT W8))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsl)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W8))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2")))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 4))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Lit (Word8 (n2w 120))],
                                                                                Lit (Word8 (n2w 3))]]],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [Lit (Word8 (n2w 1)),
                                                                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                              [App (ast.Arith ast.And (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsr)
                                                                                            (WordT W8))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsl)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W8))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v3")))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 7))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Lit (Word8 (n2w 8))],
                                                                                Lit (Word8 (n2w 3))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [App (ast.Arith ast.Or (WordT W8))
                                                                              [App (ast.Arith ast.And (WordT W8))
                                                                                  [Lit (Word8 (n2w 128)),
                                                                                    App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsr)
                                                                                            (WordT W8))
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsl)
                                                                                                    (WordT W8))
                                                                                                  [App
                                                                                                      (ast.Arith
                                                                                                        (ast.Shift Lsr)
                                                                                                        (WordT W8))
                                                                                                      [App
                                                                                                          (ast.Arith
                                                                                                            (ast.Shift
                                                                                                              Lsl)
                                                                                                            (WordT W8))
                                                                                                          [App
                                                                                                              (FromTo
                                                                                                                IntT
                                                                                                                (WordT
                                                                                                                  W8))
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v1")))],
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  3))],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w 3))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
                                                                                                Lit (Word8 (n2w 8))],
                                                                                            Lit (Word8 (n2w 3))],
                                                                                        Lit (Word8 (n2w 7))]],
                                                                                Lit (Word8 (n2w 51))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [App (ast.Arith ast.Or (WordT W8))
                                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                                      [Lit (Word8 (n2w 128)),
                                                                                        App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (ast.Arith ast.And
                                                                                                    (WordT W8))
                                                                                                  [App
                                                                                                      (ast.Arith
                                                                                                        (ast.Shift Lsl)
                                                                                                        (WordT W8))
                                                                                                      [App
                                                                                                          (ast.Arith
                                                                                                            (ast.Shift
                                                                                                              Lsr)
                                                                                                            (WordT W8))
                                                                                                          [App
                                                                                                              (ast.Arith
                                                                                                                (ast.Shift
                                                                                                                  Lsl)
                                                                                                                (WordT
                                                                                                                  W8))
                                                                                                              [App
                                                                                                                  (FromTo
                                                                                                                    IntT
                                                                                                                    (WordT
                                                                                                                      W8))
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v1")))],
                                                                                                                Lit
                                                                                                                  (Word8
                                                                                                                    (n2w
                                                                                                                      3))],
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  3))],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w 3))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 8))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 7))]],
                                                                                    App (ast.Arith ast.Or (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith ast.And (WordT W8))
                                                                                          [Lit (Word8 (n2w 15)),
                                                                                            App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (ast.Arith ast.And
                                                                                                    (WordT W8))
                                                                                                  [App
                                                                                                      (ast.Arith
                                                                                                        (ast.Shift Lsl)
                                                                                                        (WordT W8))
                                                                                                      [App
                                                                                                          (ast.Arith
                                                                                                            (ast.Shift
                                                                                                              Lsr)
                                                                                                            (WordT W8))
                                                                                                          [App
                                                                                                              (ast.Arith
                                                                                                                (ast.Shift
                                                                                                                  Lsl)
                                                                                                                (WordT
                                                                                                                  W8))
                                                                                                              [App
                                                                                                                  (FromTo
                                                                                                                    IntT
                                                                                                                    (WordT
                                                                                                                      W8))
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v1")))],
                                                                                                                Lit
                                                                                                                  (Word8
                                                                                                                    (n2w
                                                                                                                      3))],
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  4))],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w 3))],
                                                                                                    Lit
                                                                                                      (Word8
                                                                                                        (n2w 120))],
                                                                                                Lit (Word8 (n2w 3))]],
                                                                                        Lit (Word8 (n2w 96))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [App (ast.Arith ast.Or (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith ast.And (WordT W8))
                                                                                          [Lit (Word8 (n2w 15)),
                                                                                            App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (ast.Arith ast.And
                                                                                                    (WordT W8))
                                                                                                  [App
                                                                                                      (ast.Arith
                                                                                                        (ast.Shift Lsl)
                                                                                                        (WordT W8))
                                                                                                      [App
                                                                                                          (ast.Arith
                                                                                                            (ast.Shift
                                                                                                              Lsr)
                                                                                                            (WordT W8))
                                                                                                          [App
                                                                                                              (ast.Arith
                                                                                                                (ast.Shift
                                                                                                                  Lsl)
                                                                                                                (WordT
                                                                                                                  W8))
                                                                                                              [App
                                                                                                                  (FromTo
                                                                                                                    IntT
                                                                                                                    (WordT
                                                                                                                      W8))
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v1")))],
                                                                                                                Lit
                                                                                                                  (Word8
                                                                                                                    (n2w
                                                                                                                      3))],
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  4))],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w 3))],
                                                                                                    Lit
                                                                                                      (Word8
                                                                                                        (n2w 120))],
                                                                                                Lit (Word8 (n2w 3))]],
                                                                                        Lit (Word8 (n2w 240))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (Word8 (n2w 1)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]]])))

/- HOL4: riscvProg_env_40 = write «riscv_enc_arith_ror_reg» riscv_enc_arith_ror_reg_v riscvProg_env_39 -/
def riscvProg_env_40 : sem_env v :=
  write (implode (lit "riscv_enc_arith_ror_reg")) riscv_enc_arith_ror_reg_v riscvProg_env_39

/- HOL4: riscv_enc_arith_asr_reg_v =
  Closure (merge_env riscvProg_env_40 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                       Lit (Word8 80w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                             Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                          Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_asr_reg_v : v :=
  Closure (merge_env riscvProg_env_40 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 51))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 80))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 120))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 1)),
                                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 7))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 8))],
                                    Lit (Word8 (n2w 3))]],
                            Lit (Word8 (n2w 64))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_41 = write «riscv_enc_arith_asr_reg» riscv_enc_arith_asr_reg_v riscvProg_env_40 -/
def riscvProg_env_41 : sem_env v :=
  write (implode (lit "riscv_enc_arith_asr_reg")) riscv_enc_arith_asr_reg_v riscvProg_env_40

/- HOL4: riscv_enc_arith_lsr_reg_v =
  Closure (merge_env riscvProg_env_41 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                       Lit (Word8 80w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                             Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 1w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_lsr_reg_v : v :=
  Closure (merge_env riscvProg_env_41 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 51))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 80))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 120))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 1)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 7))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_42 = write «riscv_enc_arith_lsr_reg» riscv_enc_arith_lsr_reg_v riscvProg_env_41 -/
def riscvProg_env_42 : sem_env v :=
  write (implode (lit "riscv_enc_arith_lsr_reg")) riscv_enc_arith_lsr_reg_v riscvProg_env_41

/- HOL4: riscv_enc_arith_lsl_reg_v =
  Closure (merge_env riscvProg_env_42 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                       Lit (Word8 16w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                             Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 1w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_lsl_reg_v : v :=
  Closure (merge_env riscvProg_env_42 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 51))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 16))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 120))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 1)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 7))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_43 = write «riscv_enc_arith_lsl_reg» riscv_enc_arith_lsl_reg_v riscvProg_env_42 -/
def riscvProg_env_43 : sem_env v :=
  write (implode (lit "riscv_enc_arith_lsl_reg")) riscv_enc_arith_lsl_reg_v riscvProg_env_42

/- HOL4: riscv_enc_arith_add_imm_v =
  Closure (merge_env riscvProg_env_43 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 19w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith And (WordT W8))
                      [Lit (Word8 15w);
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                            Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 4w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_add_imm_v : v :=
  Closure (merge_env riscvProg_env_43 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 19))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 15)),
                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 120))],
                            Lit (Word8 (n2w 3))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 0))],
                                                    Lit (Word64 (n2w 15))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 4))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_44 = write «riscv_enc_arith_add_imm» riscv_enc_arith_add_imm_v riscvProg_env_43 -/
def riscvProg_env_44 : sem_env v :=
  write (implode (lit "riscv_enc_arith_add_imm")) riscv_enc_arith_add_imm_v riscvProg_env_43

/- HOL4: riscv_enc_arith_sub_imm_v =
  Closure (merge_env riscvProg_env_44 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 19w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith And (WordT W8))
                      [Lit (Word8 15w);
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (Arith Mul IntT)
                                                          [Lit (IntLit 4095);
                                                           App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v3»)]; Lit (Word64 0w)];
                                                                       Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                                 Lit (Word64 52w)]]]]; Lit (Word64 52w)];
                                                  Lit (Word64 52w)]; Lit (Word64 52w)]; Lit (Word64 0xF0000000000000w)];
                                         Lit (Word64 52w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (Arith Mul IntT)
                                                    [Lit (IntLit 4095);
                                                     App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                    Lit (Word64 0w)]; Lit (Word64 4095w)];
                                                              Lit (Word64 52w)]; Lit (Word64 52w)]]]]; Lit (Word64 52w)];
                                            Lit (Word64 56w)]; Lit (Word64 52w)]; Lit (Word64 0xFF0000000000000w)];
                                   Lit (Word64 52w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_sub_imm_v : v :=
  Closure (merge_env riscvProg_env_44 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 19))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 15)),
                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 120))],
                            Lit (Word8 (n2w 3))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [App (ast.Arith ast.Mul IntT)
                                                                      [Lit (IntLit (int_of_num 4095)),
                                                                        App (FromTo (WordT W64) IntT)
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl)
                                                                                    (WordT W64))
                                                                                  [App (ast.Arith ast.And (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsr)
                                                                                            (WordT W64))
                                                                                          [App (FromTo IntT (WordT W64))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v3")))],
                                                                                            Lit (Word64 (n2w 0))],
                                                                                        Lit (Word64 (n2w 4095))],
                                                                                    Lit (Word64 (n2w 52))],
                                                                                Lit (Word64 (n2w 52))]]]],
                                                                Lit (Word64 (n2w 52))],
                                                            Lit (Word64 (n2w 52))],
                                                        Lit (Word64 (n2w 52))],
                                                    Lit (Word64 (n2w 67553994410557440))],
                                                Lit (Word64 (n2w 52))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (ast.Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 4095)),
                                                                App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3")))],
                                                                                    Lit (Word64 (n2w 0))],
                                                                                Lit (Word64 (n2w 4095))],
                                                                            Lit (Word64 (n2w 52))],
                                                                        Lit (Word64 (n2w 52))]]]],
                                                        Lit (Word64 (n2w 52))],
                                                    Lit (Word64 (n2w 56))],
                                                Lit (Word64 (n2w 52))],
                                            Lit (Word64 (n2w 1148417904979476480))],
                                        Lit (Word64 (n2w 52))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_45 = write «riscv_enc_arith_sub_imm» riscv_enc_arith_sub_imm_v riscvProg_env_44 -/
def riscvProg_env_45 : sem_env v :=
  write (implode (lit "riscv_enc_arith_sub_imm")) riscv_enc_arith_sub_imm_v riscvProg_env_44

/- HOL4: riscv_enc_arith_and_imm_v =
  Closure (merge_env riscvProg_env_45 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 19w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                       Lit (Word8 112w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                            Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 4w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_and_imm_v : v :=
  Closure (merge_env riscvProg_env_45 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 19))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 112))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 0))],
                                                    Lit (Word64 (n2w 15))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 4))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_46 = write «riscv_enc_arith_and_imm» riscv_enc_arith_and_imm_v riscvProg_env_45 -/
def riscvProg_env_46 : sem_env v :=
  write (implode (lit "riscv_enc_arith_and_imm")) riscv_enc_arith_and_imm_v riscvProg_env_45

/- HOL4: riscv_enc_arith_or_imm_v =
  Closure (merge_env riscvProg_env_46 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 19w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                       Lit (Word8 96w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                            Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 4w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_or_imm_v : v :=
  Closure (merge_env riscvProg_env_46 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 19))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 96))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 0))],
                                                    Lit (Word64 (n2w 15))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 4))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_47 = write «riscv_enc_arith_or_imm» riscv_enc_arith_or_imm_v riscvProg_env_46 -/
def riscvProg_env_47 : sem_env v :=
  write (implode (lit "riscv_enc_arith_or_imm")) riscv_enc_arith_or_imm_v riscvProg_env_46

/- HOL4: riscv_enc_arith_xor_imm_v =
  Closure (merge_env riscvProg_env_47 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 19w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                       Lit (Word8 64w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                            Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 4w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_xor_imm_v : v :=
  Closure (merge_env riscvProg_env_47 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 19))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 64))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 0))],
                                                    Lit (Word64 (n2w 15))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 4))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_48 = write «riscv_enc_arith_xor_imm» riscv_enc_arith_xor_imm_v riscvProg_env_47 -/
def riscvProg_env_48 : sem_env v :=
  write (implode (lit "riscv_enc_arith_xor_imm")) riscv_enc_arith_xor_imm_v riscvProg_env_47

/- HOL4: riscv_enc_arith_add_reg_v =
  Closure (merge_env riscvProg_env_48 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith And (WordT W8))
                      [Lit (Word8 15w);
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                             Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 1w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_add_reg_v : v :=
  Closure (merge_env riscvProg_env_48 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 51))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 15)),
                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 120))],
                            Lit (Word8 (n2w 3))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 120))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 1)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 7))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_49 = write «riscv_enc_arith_add_reg» riscv_enc_arith_add_reg_v riscvProg_env_48 -/
def riscvProg_env_49 : sem_env v :=
  write (implode (lit "riscv_enc_arith_add_reg")) riscv_enc_arith_add_reg_v riscvProg_env_48

/- HOL4: riscv_enc_arith_sub_reg_v =
  Closure (merge_env riscvProg_env_49 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith And (WordT W8))
                      [Lit (Word8 15w);
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                             Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                          Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_sub_reg_v : v :=
  Closure (merge_env riscvProg_env_49 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 51))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 15)),
                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 120))],
                            Lit (Word8 (n2w 3))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 120))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 1)),
                                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 7))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 8))],
                                    Lit (Word8 (n2w 3))]],
                            Lit (Word8 (n2w 64))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_50 = write «riscv_enc_arith_sub_reg» riscv_enc_arith_sub_reg_v riscvProg_env_49 -/
def riscvProg_env_50 : sem_env v :=
  write (implode (lit "riscv_enc_arith_sub_reg")) riscv_enc_arith_sub_reg_v riscvProg_env_49

/- HOL4: riscv_enc_arith_and_reg_v =
  Closure (merge_env riscvProg_env_50 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                       Lit (Word8 112w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                             Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 1w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_and_reg_v : v :=
  Closure (merge_env riscvProg_env_50 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 51))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 112))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 120))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 1)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 7))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_51 = write «riscv_enc_arith_and_reg» riscv_enc_arith_and_reg_v riscvProg_env_50 -/
def riscvProg_env_51 : sem_env v :=
  write (implode (lit "riscv_enc_arith_and_reg")) riscv_enc_arith_and_reg_v riscvProg_env_50

/- HOL4: riscv_enc_arith_or_reg_v =
  Closure (merge_env riscvProg_env_51 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                       Lit (Word8 96w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                             Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 1w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_or_reg_v : v :=
  Closure (merge_env riscvProg_env_51 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 51))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 96))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 120))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 1)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 7))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_52 = write «riscv_enc_arith_or_reg» riscv_enc_arith_or_reg_v riscvProg_env_51 -/
def riscvProg_env_52 : sem_env v :=
  write (implode (lit "riscv_enc_arith_or_reg")) riscv_enc_arith_or_reg_v riscvProg_env_51

/- HOL4: riscv_enc_arith_xor_reg_v =
  Closure (merge_env riscvProg_env_52 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 128w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                       Lit (Word8 64w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                             Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 1w);
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_xor_reg_v : v :=
  Closure (merge_env riscvProg_env_52 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 8))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))]],
                Lit (Word8 (n2w 51))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 128)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 64))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 120))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 4))]],
                        App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 15)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 1)),
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 7))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_53 = write «riscv_enc_arith_xor_reg» riscv_enc_arith_xor_reg_v riscvProg_env_52 -/
def riscvProg_env_53 : sem_env v :=
  write (implode (lit "riscv_enc_arith_xor_reg")) riscv_enc_arith_xor_reg_v riscvProg_env_52

/- HOL4: riscv_enc_v =
  Closure (merge_env riscvProg_env_53 (merge_env arm8Prog_env_71 init_env)) «v66»
    (Mat (Var (Short «v66»))
       [(Pcon (SOME (Short «Inst»)) [Pvar «v54»],
         Mat (Var (Short «v54»))
           [(Pcon (SOME (Short «Skip»)) [],Var (Short «riscv_enc_skip»));
            (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
             App Opapp [App Opapp [Var (Short «riscv_enc_const»); Var (Short «v2»)]; Var (Short «v1»)]);
            (Pcon (SOME (Short «Arith»)) [Pvar «v47»],
             Mat (Var (Short «v47»))
               [(Pcon (SOME (Short «Binop»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
                 Mat (Var (Short «v5»))
                   [(Pcon (SOME (Short «Reg_1»)) [Pvar «v3»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «Add»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_add_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «Sub»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_sub_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «And»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_and_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «Or»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_or_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «Xor»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_xor_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)])]);
                    (Pcon (SOME (Short «Imm_1»)) [Pvar «v4»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «Add»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_add_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «Sub»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_sub_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «And»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_and_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «Or»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_or_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «Xor»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_xor_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)])])]);
                (Pcon (SOME (Short «Shift_1»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «Reg_1»)) [Pvar «v9»],
                     Mat (Var (Short «v14»))
                       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_lsl_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_lsr_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_asr_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_ror_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)])]);
                    (Pcon (SOME (Short «Imm_1»)) [Pvar «v10»],
                     Mat (Var (Short «v14»))
                       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_lsl_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_lsr_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_asr_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «riscv_enc_arith_ror_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)])])]);
                (Pcon (SOME (Short «Div_1»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «riscv_enc_arith_div»); Var (Short «v17»)]; Var (Short «v16»)];
                    Var (Short «v15»)]);
                (Pcon (SOME (Short «Longmul»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «riscv_enc_arith_longmul»); Var (Short «v21»)]; Var (Short «v20»)];
                       Var (Short «v19»)]; Var (Short «v18»)]);
                (Pcon (SOME (Short «Longdiv»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                 Var (Short «riscv_enc_skip»));
                (Pcon (SOME (Short «Addcarry»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «riscv_enc_arith_addcarry»); Var (Short «v30»)]; Var (Short «v29»)];
                       Var (Short «v28»)]; Var (Short «v27»)]);
                (Pcon (SOME (Short «Addoverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «riscv_enc_arith_addoverflow»); Var (Short «v34»)]; Var (Short «v33»)];
                       Var (Short «v32»)]; Var (Short «v31»)]);
                (Pcon (SOME (Short «Suboverflow»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «riscv_enc_arith_suboverflow»); Var (Short «v38»)]; Var (Short «v37»)];
                       Var (Short «v36»)]; Var (Short «v35»)]);
                (Pcon (SOME (Short «Imul»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                 Con (SOME (Short «::»))
                   [Lit (Word8 179w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v41»)]; Lit (Word8 3w)]; Lit (Word8 8w)];
                                Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 31w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v40»)]; Lit (Word8 3w)];
                                      Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v41»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v40»)]; Lit (Word8 3w)];
                                            Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                Lit (Word8 2w)];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v42»)]; Lit (Word8 3w)];
                                            Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 51w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v41»)]; Lit (Word8 3w)];
                                               Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                                      App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v42»)]; Lit (Word8 3w)];
                                                  Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v40»)]; Lit (Word8 3w)];
                                                  Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v41»)];
                                                        Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                               Lit (Word8 120w)]; Lit (Word8 3w)]];
                                      Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v40»)];
                                                           Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
                                                  Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 2w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v39»)];
                                                           Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                                  Lit (Word8 7w)]; Lit (Word8 19w)];
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v42»)];
                                                              Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                                     Lit (Word8 7w)];
                                                  App (Arith Or (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v39»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                           Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 80w)]];
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v42»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                           Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 240w)];
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 67w);
                                                     Con (SOME (Short «::»))
                                                       [App (Arith Or (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v39»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                                              Lit (Word8 7w)]; Lit (Word8 51w)];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith Or (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith And (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v39»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                                                              App (Arith Or (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith And (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v39»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 120w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 64w)]];
                                                           Con (SOME (Short «::»))
                                                             [App (Arith Or (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith And (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v39»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 120w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 240w)];
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 1w);
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith And (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v39»)];
                                                                                   Lit (Word8 3w)]; Lit (Word8 8w)];
                                                                             Lit (Word8 3w)]; Lit (Word8 7w)];
                                                                       Lit (Word8 51w)];
                                                                    Con (SOME (Short «::»))
                                                                      [App (Arith Or (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith And (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (Arith (Shift Lsr) (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v39»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 120w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 48w)];
                                                                       Con (SOME (Short «::»))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v39»)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 120w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 4w)];
                                                                          Con (SOME (Short «::»))
                                                                            [App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (Arith (Shift Lsr) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v39»)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 7w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 8w)];
                                                                                Lit (Word8 3w)];
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Idiv»)) [Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»],
                 If
                   (Log Orelse (App (Test Equal IntT) [Var (Short «v46»); Var (Short «v44»)])
                      (App (Test Equal IntT) [Var (Short «v46»); Var (Short «v43»)]))
                   (Con (SOME (Short «::»))
                      [Lit (Word8 179w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v44»)]; Lit (Word8 3w)];
                                      Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 79w)];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v43»)]; Lit (Word8 3w)];
                                         Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v44»)]; Lit (Word8 3w)];
                                            Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v43»)]; Lit (Word8 3w)];
                                               Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                   Lit (Word8 2w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v45»)]; Lit (Word8 3w)];
                                               Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 51w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v44»)]; Lit (Word8 3w)];
                                                  Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                                         App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v45»)];
                                                           Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                  Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 96w)]];
                                      Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v43»)];
                                                        Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                               Lit (Word8 4w)];
                                            App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v44»)];
                                                           Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                  Lit (Word8 120w)]; Lit (Word8 3w)]];
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v43»)];
                                                              Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
                                                     Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 2w)];
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v46»)];
                                                              Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                                     Lit (Word8 7w)]; Lit (Word8 19w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v46»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                           Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 128w)];
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 15w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]])
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v46»)]; Lit (Word8 3w)]; Lit (Word8 8w)];
                                Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 51w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v44»)]; Lit (Word8 3w)];
                                      Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                             App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v46»)]; Lit (Word8 3w)];
                                            Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 64w)]];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v43»)]; Lit (Word8 3w)];
                                         Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v44»)]; Lit (Word8 3w)];
                                            Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v43»)]; Lit (Word8 3w)];
                                               Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                   Lit (Word8 2w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v45»)]; Lit (Word8 3w)];
                                               Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 51w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v44»)]; Lit (Word8 3w)];
                                                  Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                                         App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v45»)];
                                                           Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                  Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 96w)]];
                                      Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v43»)];
                                                        Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                               Lit (Word8 4w)];
                                            App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v44»)];
                                                           Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                  Lit (Word8 120w)]; Lit (Word8 3w)]];
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v43»)];
                                                              Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
                                                     Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 2w)];
                                            Con (SOME (Short «[]»)) []]]]]]]]]))]);
            (Pcon (SOME (Short «Mem»)) [Pvar «v52»; Pvar «v51»; Pvar «v50»],
             Mat (Var (Short «v50»))
               [(Pcon (SOME (Short «Addr»)) [Pvar «v49»; Pvar «v48»],
                 Mat (Var (Short «v52»))
                   [(Pcon (SOME (Short «Load»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «riscv_enc_mem_load»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Load8»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «riscv_enc_mem_load8»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Load16»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «riscv_enc_mem_load16»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Load32»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «riscv_enc_mem_load32»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «riscv_enc_mem_store»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store8»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «riscv_enc_mem_store8»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store16»)) [],
                     App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «riscv_enc_mem_store16»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store32»)) [],
                     App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «riscv_enc_mem_store32»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)])])]); (Pcon (SOME (Short «Fp»)) [Pvar «v53»],Var (Short «riscv_enc_skip»))]);
        (Pcon (SOME (Short «Jump_1»)) [Pvar «v55»],App Opapp [Var (Short «riscv_enc_jump»); Var (Short «v55»)]);
        (Pcon (SOME (Short «Jumpcmp»)) [Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»],
         Mat (Var (Short «v59»))
           [(Pcon (SOME (Short «Reg_1»)) [Pvar «v56»],
             Mat (Var (Short «v61»))
               [(Pcon (SOME (Short «Equal_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_equal_reg»); Var (Short «v60»)]; Var (Short «v56»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Lower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_lower_reg»); Var (Short «v60»)]; Var (Short «v56»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Less_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_less_reg»); Var (Short «v60»)]; Var (Short «v56»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Test»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_test_reg»); Var (Short «v60»)]; Var (Short «v56»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Notequal»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_notequal_reg»); Var (Short «v60»)]; Var (Short «v56»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Notlower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_notlower_reg»); Var (Short «v60»)]; Var (Short «v56»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Notless»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_notless_reg»); Var (Short «v60»)]; Var (Short «v56»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Nottest»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_nottest_reg»); Var (Short «v60»)]; Var (Short «v56»)];
                    Var (Short «v58»)])]);
            (Pcon (SOME (Short «Imm_1»)) [Pvar «v57»],
             Mat (Var (Short «v61»))
               [(Pcon (SOME (Short «Equal_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_equal_imm»); Var (Short «v60»)]; Var (Short «v57»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Lower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_lower_imm»); Var (Short «v60»)]; Var (Short «v57»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Less_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_less_imm»); Var (Short «v60»)]; Var (Short «v57»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Test»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_test_imm»); Var (Short «v60»)]; Var (Short «v57»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Notequal»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_notequal_imm»); Var (Short «v60»)]; Var (Short «v57»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Notlower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_notlower_imm»); Var (Short «v60»)]; Var (Short «v57»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Notless»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_notless_imm»); Var (Short «v60»)]; Var (Short «v57»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Nottest»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «riscv_enc_jumpcmp_nottest_imm»); Var (Short «v60»)]; Var (Short «v57»)];
                    Var (Short «v58»)])])]);
        (Pcon (SOME (Short «Call»)) [Pvar «v62»],App Opapp [Var (Short «riscv_enc_call»); Var (Short «v62»)]);
        (Pcon (SOME (Short «Jumpreg»)) [Pvar «v63»],App Opapp [Var (Short «riscv_enc_jumpreg»); Var (Short «v63»)]);
        (Pcon (SOME (Short «Loc»)) [Pvar «v65»; Pvar «v64»],
         App Opapp [App Opapp [Var (Short «riscv_enc_loc»); Var (Short «v65»)]; Var (Short «v64»)])]) -/
def riscv_enc_v : v :=
  Closure (merge_env riscvProg_env_53 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v66"))
    (Mat (Ident («namespace».Short (implode (lit "v66"))))
      [(Pcon (some («namespace».Short (implode (lit "Inst")))) [Pvar (implode (lit "v54"))],
          Mat (Ident («namespace».Short (implode (lit "v54"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
                Ident («namespace».Short (implode (lit "riscv_enc_skip")))),
              (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "riscv_enc_const"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v47"))],
                Mat (Ident («namespace».Short (implode (lit "v47"))))
                  [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                          Pvar (implode (lit "v5"))],
                      Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v3"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_add_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_sub_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_and_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_or_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_xor_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))])]),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v4"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_add_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_sub_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_and_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_or_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_xor_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))])])]),
                    (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                          Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v9"))],
                            Mat (Ident («namespace».Short (implode (lit "v14"))))
                              [(Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsl")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_lsl_reg"))),
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v9")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsr")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_lsr_reg"))),
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v9")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Asr")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_asr_reg"))),
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v9")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ror")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_ror_reg"))),
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v9")))])]),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v10"))],
                            Mat (Ident («namespace».Short (implode (lit "v14"))))
                              [(Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsl")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_lsl_imm"))),
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v10")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsr")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_lsr_imm"))),
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v10")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Asr")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_asr_imm"))),
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v10")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ror")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "riscv_enc_arith_ror_imm"))),
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v10")))])])]),
                    (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                        [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_arith_div"))),
                                  Ident («namespace».Short (implode (lit "v17")))],
                              Ident («namespace».Short (implode (lit "v16")))],
                          Ident («namespace».Short (implode (lit "v15")))]),
                    (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                          Pvar (implode (lit "v18"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "riscv_enc_arith_longmul"))),
                                      Ident («namespace».Short (implode (lit "v21")))],
                                  Ident («namespace».Short (implode (lit "v20")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v18")))]),
                    (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                        [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                          Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                      Ident («namespace».Short (implode (lit "riscv_enc_skip")))),
                    (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                        [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                          Pvar (implode (lit "v27"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "riscv_enc_arith_addcarry"))),
                                      Ident («namespace».Short (implode (lit "v30")))],
                                  Ident («namespace».Short (implode (lit "v29")))],
                              Ident («namespace».Short (implode (lit "v28")))],
                          Ident («namespace».Short (implode (lit "v27")))]),
                    (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                        [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                          Pvar (implode (lit "v31"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "riscv_enc_arith_addoverflow"))),
                                      Ident («namespace».Short (implode (lit "v34")))],
                                  Ident («namespace».Short (implode (lit "v33")))],
                              Ident («namespace».Short (implode (lit "v32")))],
                          Ident («namespace».Short (implode (lit "v31")))]),
                    (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                        [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                          Pvar (implode (lit "v35"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "riscv_enc_arith_suboverflow"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v37")))],
                              Ident («namespace».Short (implode (lit "v36")))],
                          Ident («namespace».Short (implode (lit "v35")))]),
                    (Pcon (some («namespace».Short (implode (lit "Imul"))))
                        [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                          Pvar (implode (lit "v39"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 179)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v41")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 8))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 31))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v40")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 120))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 4))],
                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v41")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 4))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 120))],
                                          Lit (Word8 (n2w 3))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v40")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 7))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 8))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 2))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v42")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 8))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 7))],
                                              Lit (Word8 (n2w 51))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v41")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 8))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 7))],
                                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v42")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 4))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 120))],
                                                      Lit (Word8 (n2w 3))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v40")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 120))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 4))],
                                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v41")))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 4))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 120))],
                                                          Lit (Word8 (n2w 3))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith ast.Or (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v40")))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 7))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 8))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 2))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v39")))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 8))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 7))],
                                                              Lit (Word8 (n2w 19))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.Or (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith ast.And (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v42")))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 8))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 7))],
                                                                  App (ast.Arith ast.Or (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith ast.And (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v39")))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 4))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 120))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 80))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith ast.And (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v42")))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 4))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 120))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 240))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 67)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [App (ast.Arith ast.Or (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W8))
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v39")))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 8))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 7))],
                                                                              Lit (Word8 (n2w 51))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App (ast.Arith ast.Or (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W8))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W8))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v39")))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 8))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 7))],
                                                                                  App (ast.Arith ast.Or (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W8))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
                                                                                                          (WordT W8))
                                                                                                        [App
                                                                                                            (FromTo IntT
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v39")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 4))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 120))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 64))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W8))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
                                                                                                          (WordT W8))
                                                                                                        [App
                                                                                                            (FromTo IntT
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v39")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 4))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 120))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 240))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 1)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [App
                                                                                            (ast.Arith ast.Or
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W8))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W8))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              (ast.Shift
                                                                                                                Lsl)
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [App
                                                                                                                (FromTo
                                                                                                                  IntT
                                                                                                                  (WordT
                                                                                                                    W8))
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v39")))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 8))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 7))],
                                                                                              Lit (Word8 (n2w 51))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [App
                                                                                                (ast.Arith ast.Or
                                                                                                  (WordT W8))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W8))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              (ast.Shift
                                                                                                                Lsl)
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [App
                                                                                                                (ast.Arith
                                                                                                                  (ast.Shift
                                                                                                                    Lsr)
                                                                                                                  (WordT
                                                                                                                    W8))
                                                                                                                [App
                                                                                                                    (ast.Arith
                                                                                                                      (ast.Shift
                                                                                                                        Lsl)
                                                                                                                      (WordT
                                                                                                                        W8))
                                                                                                                    [App
                                                                                                                        (FromTo
                                                                                                                          IntT
                                                                                                                          (WordT
                                                                                                                            W8))
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v39")))],
                                                                                                                      Lit
                                                                                                                        (Word8
                                                                                                                          (n2w
                                                                                                                            3))],
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        4))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                120))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 48))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [App
                                                                                                                (ast.Arith
                                                                                                                  (ast.Shift
                                                                                                                    Lsl)
                                                                                                                  (WordT
                                                                                                                    W8))
                                                                                                                [App
                                                                                                                    (FromTo
                                                                                                                      IntT
                                                                                                                      (WordT
                                                                                                                        W8))
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v39")))],
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        3))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    120))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 4))],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [App
                                                                                                                (ast.Arith
                                                                                                                  (ast.Shift
                                                                                                                    Lsl)
                                                                                                                  (WordT
                                                                                                                    W8))
                                                                                                                [App
                                                                                                                    (ast.Arith
                                                                                                                      (ast.Shift
                                                                                                                        Lsr)
                                                                                                                      (WordT
                                                                                                                        W8))
                                                                                                                    [App
                                                                                                                        (ast.Arith
                                                                                                                          (ast.Shift
                                                                                                                            Lsl)
                                                                                                                          (WordT
                                                                                                                            W8))
                                                                                                                        [App
                                                                                                                            (FromTo
                                                                                                                              IntT
                                                                                                                              (WordT
                                                                                                                                W8))
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v39")))],
                                                                                                                          Lit
                                                                                                                            (Word8
                                                                                                                              (n2w
                                                                                                                                3))],
                                                                                                                      Lit
                                                                                                                        (Word8
                                                                                                                          (n2w
                                                                                                                            7))],
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        3))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    8))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]]]]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                        [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44")),
                          Pvar (implode (lit "v43"))],
                      If
                        (Log Orelse
                          (App (ast.Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v46"))),
                              Ident («namespace».Short (implode (lit "v44")))])
                          (App (ast.Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v46"))),
                              Ident («namespace».Short (implode (lit "v43")))]))
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 179)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith ast.Or (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v44")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 8))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 79))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith ast.Or (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v43")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 120))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v44")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 120))],
                                            Lit (Word8 (n2w 3))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v43")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 7))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 8))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 2))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith ast.Or (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v45")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 8))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 7))],
                                                Lit (Word8 (n2w 51))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith ast.Or (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v44")))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 8))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 7))],
                                                    App (ast.Arith ast.Or (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v45")))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 120))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 96))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith ast.Or (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v43")))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 120))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 4))],
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v44")))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 120))],
                                                            Lit (Word8 (n2w 3))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App (ast.Arith ast.Or (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v43")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 7))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 8))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 2))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [App (ast.Arith ast.Or (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v46")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 8))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 7))],
                                                                Lit (Word8 (n2w 19))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App (ast.Arith ast.Or (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v46")))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Lit (Word8 (n2w 4))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 120))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 128))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (Word8 (n2w 15)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (Word8 (n2w 0)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]]]]]]]]]])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v46")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 8))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 51))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith ast.Or (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v44")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 8))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 7))],
                                    App (ast.Arith ast.Or (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v46")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 120))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 64))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith ast.Or (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v43")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 120))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v44")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 120))],
                                            Lit (Word8 (n2w 3))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v43")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 7))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 8))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 2))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith ast.Or (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v45")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 8))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 7))],
                                                Lit (Word8 (n2w 51))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith ast.Or (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v44")))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 8))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 7))],
                                                    App (ast.Arith ast.Or (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v45")))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 120))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 96))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith ast.Or (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v43")))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 120))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 4))],
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v44")))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 120))],
                                                            Lit (Word8 (n2w 3))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App (ast.Arith ast.Or (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v43")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 7))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 8))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 2))],
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]))]),
              (Pcon (some («namespace».Short (implode (lit "Mem"))))
                  [Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                Mat (Ident («namespace».Short (implode (lit "v50"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                      Mat (Ident («namespace».Short (implode (lit "v52"))))
                        [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "riscv_enc_mem_load"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "riscv_enc_mem_load8"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "riscv_enc_mem_load16"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "riscv_enc_mem_load32"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "riscv_enc_mem_store"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "riscv_enc_mem_store8"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "riscv_enc_mem_store16"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "riscv_enc_mem_store32"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))])])]),
              (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v53"))],
                Ident («namespace».Short (implode (lit "riscv_enc_skip"))))]),
        (Pcon (some («namespace».Short (implode (lit "Jump_1")))) [Pvar (implode (lit "v55"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "riscv_enc_jump"))),
              Ident («namespace».Short (implode (lit "v55")))]),
        (Pcon (some («namespace».Short (implode (lit "Jumpcmp"))))
            [Pvar (implode (lit "v61")), Pvar (implode (lit "v60")), Pvar (implode (lit "v59")),
              Pvar (implode (lit "v58"))],
          Mat (Ident («namespace».Short (implode (lit "v59"))))
            [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v56"))],
                Mat (Ident («namespace».Short (implode (lit "v61"))))
                  [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_equal_reg"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v56")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_lower_reg"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v56")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_less_reg"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v56")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Test")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_test_reg"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v56")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_notequal_reg"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v56")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_notlower_reg"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v56")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_notless_reg"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v56")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_nottest_reg"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v56")))],
                          Ident («namespace».Short (implode (lit "v58")))])]),
              (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v57"))],
                Mat (Ident («namespace».Short (implode (lit "v61"))))
                  [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_equal_imm"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_lower_imm"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_less_imm"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Test")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_test_imm"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_notequal_imm"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_notlower_imm"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_notless_imm"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "riscv_enc_jumpcmp_nottest_imm"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v58")))])])]),
        (Pcon (some («namespace».Short (implode (lit "Call")))) [Pvar (implode (lit "v62"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "riscv_enc_call"))),
              Ident («namespace».Short (implode (lit "v62")))]),
        (Pcon (some («namespace».Short (implode (lit "Jumpreg")))) [Pvar (implode (lit "v63"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "riscv_enc_jumpreg"))),
              Ident («namespace».Short (implode (lit "v63")))]),
        (Pcon (some («namespace».Short (implode (lit "Loc")))) [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "riscv_enc_loc"))),
                  Ident («namespace».Short (implode (lit "v65")))],
              Ident («namespace».Short (implode (lit "v64")))])])

/- HOL4: riscvProg_env_54 = write «riscv_enc» riscv_enc_v riscvProg_env_53 -/
def riscvProg_env_54 : sem_env v := write (implode (lit "riscv_enc")) riscv_enc_v riscvProg_env_53

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def riscv_config_v : v := (HOL.Aux.specPick fun x => ASM_ASM_CONFIG_TYPE riscv_config x ∧
  ∀ (po' : Nat → Nat → Prop),
    ∃ refs' po'',
      eval_rel
          (build_state
            [W8array
                [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0],
              W8array
                [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0],
              Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v,
              W8array [n2w 0], Refv count_init_val, Refv freq_init_val, Refv (Conv (some (ExnStamp 0)) []),
              Refv isEOF_init_val,
              Refv (Conv (some (TypeStamp (implode (lit "Inl")) 4 0)) [Litv (StrLit (implode []))]),
              Refv errorMessage_init_val, Refv Repl_init_readNextString_v]
            po')
          (merge_env riscvProg_env_54 (merge_env arm8Prog_env_71 init_env))
          (Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Con (some («namespace».Short (implode (lit "Risc_v")))) [],
              Ident («namespace».Short (implode (lit "riscv_enc"))),
              App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
              Lit (IntLit (int_of_num 2)),
              Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 1))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (IntLit (int_of_num 2)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (IntLit (int_of_num 3)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (IntLit (int_of_num 4)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (IntLit (int_of_num 31)),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
              Lit (IntLit (int_of_num 32)), Lit (IntLit (int_of_num 0)),
              App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
              Fun (implode (lit "v2"))
                (Fun (implode (lit "v1"))
                  (Log Andalso
                    (If
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Con (some («namespace».Short (implode (lit "Inl"))))
                            [Con (some («namespace».Short (implode (lit "Sub")))) []]])
                      (App (ast.Test (Compare Lt) IntT)
                        [Lit (IntLit (-int_of_num 2048)), Ident («namespace».Short (implode (lit "v1")))])
                      (App (ast.Test (Compare Leq) IntT)
                        [Lit (IntLit (-int_of_num 2048)), Ident («namespace».Short (implode (lit "v1")))]))
                    (App (ast.Test (Compare Leq) IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2047))]))),
              Con none [Lit (IntLit (-int_of_num 2048)), Lit (IntLit (int_of_num 2047))],
              Con none [Lit (IntLit (-int_of_num 2048)), Lit (IntLit (int_of_num 2047))],
              Con none [Lit (IntLit (-int_of_num 2048)), Lit (IntLit (int_of_num 2047))],
              Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147481599))],
              Con none [Lit (IntLit (-int_of_num 1048568)), Lit (IntLit (int_of_num 1048579))],
              Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147481599))]])
          (build_state
            (APPEND
              [W8array
                  [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0],
                W8array
                  [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0],
                Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v,
                W8array [n2w 0], Refv count_init_val, Refv freq_init_val, Refv (Conv (some (ExnStamp 0)) []),
                Refv isEOF_init_val,
                Refv (Conv (some (TypeStamp (implode (lit "Inl")) 4 0)) [Litv (StrLit (implode []))]),
                Refv errorMessage_init_val, Refv Repl_init_readNextString_v]
              refs')
            po'')
          x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Con (some («namespace».Short (implode (lit "Risc_v")))) [],
                Ident («namespace».Short (implode (lit "riscv_enc"))),
                App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Lit (IntLit (int_of_num 2)),
                Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 1))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (IntLit (int_of_num 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (IntLit (int_of_num 2)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (IntLit (int_of_num 3)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (IntLit (int_of_num 4)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (IntLit (int_of_num 31)),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                Lit (IntLit (int_of_num 32)), Lit (IntLit (int_of_num 0)),
                App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Fun (implode (lit "v2"))
                  (Fun (implode (lit "v1"))
                    (Log Andalso
                      (If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Con (some («namespace».Short (implode (lit "Inl"))))
                              [Con (some («namespace».Short (implode (lit "Sub")))) []]])
                        (App (ast.Test (Compare Lt) IntT)
                          [Lit (IntLit (-int_of_num 2048)), Ident («namespace».Short (implode (lit "v1")))])
                        (App (ast.Test (Compare Leq) IntT)
                          [Lit (IntLit (-int_of_num 2048)), Ident («namespace».Short (implode (lit "v1")))]))
                      (App (ast.Test (Compare Leq) IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2047))]))),
                Con none [Lit (IntLit (-int_of_num 2048)), Lit (IntLit (int_of_num 2047))],
                Con none [Lit (IntLit (-int_of_num 2048)), Lit (IntLit (int_of_num 2047))],
                Con none [Lit (IntLit (-int_of_num 2048)), Lit (IntLit (int_of_num 2047))],
                Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147481599))],
                Con none [Lit (IntLit (-int_of_num 1048568)), Lit (IntLit (int_of_num 1048579))],
                Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147481599))]]) →
          refs' = [])).val

/- HOL4: riscvProg_env_55 = write «riscv_config» riscv_config_v riscvProg_env_54 -/
def riscvProg_env_55 : sem_env v := write (implode (lit "riscv_config")) riscv_config_v riscvProg_env_54

/- HOL4: riscvProg_env_56 = write_mod «riscvProg» riscvProg_env_55 arm8Prog_env_71 -/
def riscvProg_env_56 : sem_env v := write_mod (implode (lit "riscvProg")) riscvProg_env_55 arm8Prog_env_71

/- HOL4: ∀a b c. riscv_enc_Mem_Store a b c = riscv_enc (Inst (Mem Store a (Addr b c))) -/
def riscv_enc_Mem_Store (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (Mem Store a (Addr b c)))

/- HOL4: ∀a b c. riscv_enc_Mem_Store8 a b c = riscv_enc (Inst (Mem Store8 a (Addr b c))) -/
def riscv_enc_Mem_Store8 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (Mem Store8 a (Addr b c)))

/- HOL4: ∀a b c. riscv_enc_Mem_Store32 a b c = riscv_enc (Inst (Mem Store32 a (Addr b c))) -/
def riscv_enc_Mem_Store32 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (Mem Store32 a (Addr b c)))

/- HOL4: ∀a b c. riscv_enc_Mem_Store16 a b c = riscv_enc (Inst (Mem Store16 a (Addr b c))) -/
def riscv_enc_Mem_Store16 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (Mem Store16 a (Addr b c)))

/- HOL4: ∀a b c. riscv_enc_Mem_Load a b c = riscv_enc (Inst (Mem Load a (Addr b c))) -/
def riscv_enc_Mem_Load (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (Mem Load a (Addr b c)))

/- HOL4: ∀a b c. riscv_enc_Mem_Load8 a b c = riscv_enc (Inst (Mem Load8 a (Addr b c))) -/
def riscv_enc_Mem_Load8 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (Mem Load8 a (Addr b c)))

/- HOL4: ∀a b c. riscv_enc_Mem_Load32 a b c = riscv_enc (Inst (Mem Load32 a (Addr b c))) -/
def riscv_enc_Mem_Load32 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (Mem Load32 a (Addr b c)))

/- HOL4: ∀a b c. riscv_enc_Mem_Load16 a b c = riscv_enc (Inst (Mem Load16 a (Addr b c))) -/
def riscv_enc_Mem_Load16 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (Mem Load16 a (Addr b c)))

/- HOL4: ∀n c. riscv_enc_Loc n c = riscv_enc (Loc n c) -/
def riscv_enc_Loc (n : Nat) (c : Int) : List (word (Fin 8)) := riscv_enc (Loc n c)

/- HOL4: ∀c. riscv_enc_JumpReg c = riscv_enc (JumpReg c) -/
def riscv_enc_JumpReg (c : Nat) : List (word (Fin 8)) := riscv_enc (JumpReg c)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_Test_Reg n c c0 = riscv_enc (JumpCmp Test n (Reg c) c0) -/
def riscv_enc_JumpCmp_Test_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp asm.Test n (Reg c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_Test_Imm n c c0 = riscv_enc (JumpCmp Test n (Imm c) c0) -/
def riscv_enc_JumpCmp_Test_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp asm.Test n (Imm c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_NotTest_Reg n c c0 = riscv_enc (JumpCmp NotTest n (Reg c) c0) -/
def riscv_enc_JumpCmp_NotTest_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp NotTest n (Reg c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_NotTest_Imm n c c0 = riscv_enc (JumpCmp NotTest n (Imm c) c0) -/
def riscv_enc_JumpCmp_NotTest_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp NotTest n (Imm c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_NotLower_Reg n c c0 = riscv_enc (JumpCmp NotLower n (Reg c) c0) -/
def riscv_enc_JumpCmp_NotLower_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp NotLower n (Reg c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_NotLower_Imm n c c0 = riscv_enc (JumpCmp NotLower n (Imm c) c0) -/
def riscv_enc_JumpCmp_NotLower_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp NotLower n (Imm c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_NotLess_Reg n c c0 = riscv_enc (JumpCmp NotLess n (Reg c) c0) -/
def riscv_enc_JumpCmp_NotLess_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp NotLess n (Reg c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_NotLess_Imm n c c0 = riscv_enc (JumpCmp NotLess n (Imm c) c0) -/
def riscv_enc_JumpCmp_NotLess_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp NotLess n (Imm c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_NotEqual_Reg n c c0 = riscv_enc (JumpCmp NotEqual n (Reg c) c0) -/
def riscv_enc_JumpCmp_NotEqual_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp NotEqual n (Reg c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_NotEqual_Imm n c c0 = riscv_enc (JumpCmp NotEqual n (Imm c) c0) -/
def riscv_enc_JumpCmp_NotEqual_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp NotEqual n (Imm c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_Lower_Reg n c c0 = riscv_enc (JumpCmp Lower n (Reg c) c0) -/
def riscv_enc_JumpCmp_Lower_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp Lower n (Reg c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_Lower_Imm n c c0 = riscv_enc (JumpCmp Lower n (Imm c) c0) -/
def riscv_enc_JumpCmp_Lower_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp Lower n (Imm c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_Less_Reg n c c0 = riscv_enc (JumpCmp Less n (Reg c) c0) -/
def riscv_enc_JumpCmp_Less_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp asm.Less n (Reg c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_Less_Imm n c c0 = riscv_enc (JumpCmp Less n (Imm c) c0) -/
def riscv_enc_JumpCmp_Less_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp asm.Less n (Imm c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_Equal_Reg n c c0 = riscv_enc (JumpCmp Equal n (Reg c) c0) -/
def riscv_enc_JumpCmp_Equal_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp asm.Equal n (Reg c) c0)

/- HOL4: ∀n c c0. riscv_enc_JumpCmp_Equal_Imm n c c0 = riscv_enc (JumpCmp Equal n (Imm c) c0) -/
def riscv_enc_JumpCmp_Equal_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  riscv_enc (JumpCmp asm.Equal n (Imm c) c0)

/- HOL4: ∀c. riscv_enc_Jump c = riscv_enc (Jump c) -/
def riscv_enc_Jump (c : Int) : List (word (Fin 8)) := riscv_enc (Jump c)

/- HOL4: ∀n c. riscv_enc_Const n c = riscv_enc (Inst (Const n c)) -/
def riscv_enc_Const (n : Nat) (c : Int) : List (word (Fin 8)) := riscv_enc (Inst (Const n c))

/- HOL4: ∀c. riscv_enc_Call c = riscv_enc (Call c) -/
def riscv_enc_Call (c : Int) : List (word (Fin 8)) := riscv_enc (Call c)

/- HOL4: ∀a b c. riscv_enc_Arith_Xor_Reg a b c = riscv_enc (Inst (Arith (Binop Xor a b (Reg c)))) -/
def riscv_enc_Arith_Xor_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (Binop asm.Xor a b (Reg c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Xor_Imm a b c = riscv_enc (Inst (Arith (Binop Xor a b (Imm c)))) -/
def riscv_enc_Arith_Xor_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (Binop asm.Xor a b (Imm c))))

/- HOL4: ∀a b c d. riscv_enc_Arith_SubOverflow a b c d = riscv_enc (Inst (Arith (SubOverflow a b c d))) -/
def riscv_enc_Arith_SubOverflow (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (SubOverflow a b c d)))

/- HOL4: ∀a b c. riscv_enc_Arith_Sub_Reg a b c = riscv_enc (Inst (Arith (Binop Sub a b (Reg c)))) -/
def riscv_enc_Arith_Sub_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (Binop asm.Sub a b (Reg c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Sub_Imm a b c = riscv_enc (Inst (Arith (Binop Sub a b (Imm c)))) -/
def riscv_enc_Arith_Sub_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (Binop asm.Sub a b (Imm c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Ror_Reg a b c = riscv_enc (Inst (Arith (Shift Ror a b (Reg c)))) -/
def riscv_enc_Arith_Ror_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (asm.Shift Ror a b (Reg c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Ror_Imm a b c = riscv_enc (Inst (Arith (Shift Ror a b (Imm c)))) -/
def riscv_enc_Arith_Ror_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (asm.Shift Ror a b (Imm c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Or_Reg a b c = riscv_enc (Inst (Arith (Binop Or a b (Reg c)))) -/
def riscv_enc_Arith_Or_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (Binop asm.Or a b (Reg c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Or_Imm a b c = riscv_enc (Inst (Arith (Binop Or a b (Imm c)))) -/
def riscv_enc_Arith_Or_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (Binop asm.Or a b (Imm c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Lsr_Reg a b c = riscv_enc (Inst (Arith (Shift Lsr a b (Reg c)))) -/
def riscv_enc_Arith_Lsr_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (asm.Shift Lsr a b (Reg c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Lsr_Imm a b c = riscv_enc (Inst (Arith (Shift Lsr a b (Imm c)))) -/
def riscv_enc_Arith_Lsr_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (asm.Shift Lsr a b (Imm c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Lsl_Reg a b c = riscv_enc (Inst (Arith (Shift Lsl a b (Reg c)))) -/
def riscv_enc_Arith_Lsl_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (asm.Shift Lsl a b (Reg c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Lsl_Imm a b c = riscv_enc (Inst (Arith (Shift Lsl a b (Imm c)))) -/
def riscv_enc_Arith_Lsl_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (asm.Shift Lsl a b (Imm c))))

/- HOL4: ∀a b c d. riscv_enc_Arith_LongMul a b c d = riscv_enc (Inst (Arith (LongMul a b c d))) -/
def riscv_enc_Arith_LongMul (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (LongMul a b c d)))

/- HOL4: ∀a b c d e. riscv_enc_Arith_LongDiv a b c d e = riscv_enc (Inst (Arith (LongDiv a b c d e))) -/
def riscv_enc_Arith_LongDiv (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (LongDiv a b c d e)))

/- HOL4: ∀a b c. riscv_enc_Arith_Div a b c = riscv_enc (Inst (Arith (Div a b c))) -/
def riscv_enc_Arith_Div (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (asm.Div a b c)))

/- HOL4: ∀a b c. riscv_enc_Arith_Asr_Reg a b c = riscv_enc (Inst (Arith (Shift Asr a b (Reg c)))) -/
def riscv_enc_Arith_Asr_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (asm.Shift Asr a b (Reg c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Asr_Imm a b c = riscv_enc (Inst (Arith (Shift Asr a b (Imm c)))) -/
def riscv_enc_Arith_Asr_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (asm.Shift Asr a b (Imm c))))

/- HOL4: ∀a b c. riscv_enc_Arith_And_Reg a b c = riscv_enc (Inst (Arith (Binop And a b (Reg c)))) -/
def riscv_enc_Arith_And_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (Binop asm.And a b (Reg c))))

/- HOL4: ∀a b c. riscv_enc_Arith_And_Imm a b c = riscv_enc (Inst (Arith (Binop And a b (Imm c)))) -/
def riscv_enc_Arith_And_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (Binop asm.And a b (Imm c))))

/- HOL4: ∀a b c d. riscv_enc_Arith_AddOverflow a b c d = riscv_enc (Inst (Arith (AddOverflow a b c d))) -/
def riscv_enc_Arith_AddOverflow (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (AddOverflow a b c d)))

/- HOL4: ∀a b c d. riscv_enc_Arith_AddCarry a b c d = riscv_enc (Inst (Arith (AddCarry a b c d))) -/
def riscv_enc_Arith_AddCarry (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (AddCarry a b c d)))

/- HOL4: ∀a b c. riscv_enc_Arith_Add_Reg a b c = riscv_enc (Inst (Arith (Binop Add a b (Reg c)))) -/
def riscv_enc_Arith_Add_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (Binop asm.Add a b (Reg c))))

/- HOL4: ∀a b c. riscv_enc_Arith_Add_Imm a b c = riscv_enc (Inst (Arith (Binop Add a b (Imm c)))) -/
def riscv_enc_Arith_Add_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  riscv_enc (Inst (asm.Arith (Binop asm.Add a b (Imm c))))

end riscvProg
