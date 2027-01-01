import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg1
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace mipsProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (AddCarry AddOverflow Addr Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFromInt FPLess FPLessEqual FPMov FPMul FPNeg FPSqrt FPSub FPToInt Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Skip Store Store16 Store32 Store8 SubOverflow Xor addr asm asm_config binop cmp fp inst memop reg_imm)
open ast (Andalso App Asr BoolT Compare Con Equality FromTo Fun Ident If IntLit IntT Leq Let Lit Log Lsl Lsr Lt Mat Opapp Orelse Pcon Pvar Ror StrLit W64 W8 Word64 Word8 WordT exp lop op opb pat prim_type shift test word_size)
open mips_target (mips_config mips_enc)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE PAIR_TYPE WORD build_state no_change_refs)
open mlstring (implode mlstring)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open riscvProg (riscvProg_env_56)
open semanticPrimitives (Closure Conv ExnStamp Litv Refv TypeStamp W8array sem_env stamp state store_v v)

/- HOL4: mips_enc_arith_addoverflow_v =
  Closure (merge_env mipsProg_env_29 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Short «::»))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 224w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                             Lit (Word8 5w)]];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 8w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 38w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 32w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 8w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 39w);
                                      Con (SOME (Short «::»))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 3w);
                                            App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                           Lit (Word8 3w)]; Lit (Word8 6w)]; Lit (Word8 3w)];
                                                  Lit (Word8 24w)]; Lit (Word8 3w)]];
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 224w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
                                               App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                              Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]; Lit (Word8 3w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 45w);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 3w);
                                                        App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 6w)]; Lit (Word8 3w)];
                                                              Lit (Word8 24w)]; Lit (Word8 3w)]];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith Or (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [Lit (Word8 224w);
                                                              App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith And (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v3»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 56w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 5w)]];
                                                           App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith And (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 248w)]; Lit (Word8 3w)]];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v4»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 38w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 0w);
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (Arith (Shift Lsr) (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v4»)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 248w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 32w)];
                                                                    Con (SOME (Short «::»))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith And (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (Arith (Shift Lsr) (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v4»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)];
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 36w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 0w);
                                                                             Con (SOME (Short «::»))
                                                                               [App (Arith (Shift Lsr) (WordT W8))
                                                                                  [App (Arith And (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsr) (WordT W8))
                                                                                           [App
                                                                                              (Arith (Shift Lsl)
                                                                                                 (WordT W8))
                                                                                              [App
                                                                                                 (FromTo IntT (WordT W8))
                                                                                                 [Var (Short «v4»)];
                                                                                               Lit (Word8 3w)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                                Con (SOME (Short «::»))
                                                                                  [App (Arith Or (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsr) (WordT W8))
                                                                                           [App (Arith And (WordT W8))
                                                                                              [App
                                                                                                 (Arith (Shift Lsl)
                                                                                                    (WordT W8))
                                                                                                 [App
                                                                                                    (Arith (Shift Lsr)
                                                                                                       (WordT W8))
                                                                                                    [App
                                                                                                       (Arith
                                                                                                          (Shift Lsl)
                                                                                                          (WordT W8))
                                                                                                       [App
                                                                                                          (FromTo IntT
                                                                                                             (WordT W8))
                                                                                                          [Var
                                                                                                             (Short «v4»)];
                                                                                                        Lit (Word8 3w)];
                                                                                                     Lit (Word8 3w)];
                                                                                                  Lit (Word8 3w)];
                                                                                               Lit (Word8 248w)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 7w)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Word8 254w);
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]])))) -/
def mips_enc_arith_addoverflow_v : v :=
  Closure (merge_env mipsProg_env_29 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.And (WordT W8))
                [Lit (Word8 (n2w 3)),
                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 6))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 24))],
                      Lit (Word8 (n2w 3))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [Lit (Word8 (n2w 224)),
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
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 5))]],
                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 248))],
                          Lit (Word8 (n2w 3))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 8)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 38)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 32)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 8)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 39)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 3)),
                                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [Lit (Word8 (n2w 224)),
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
                                                                      Lit (Word8 (n2w 56))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 5))]],
                                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 248))],
                                                          Lit (Word8 (n2w 3))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 248))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 45)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 3)),
                                                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v3")))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 6))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 24))],
                                                                      Lit (Word8 (n2w 3))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [Lit (Word8 (n2w 224)),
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
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 56))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 5))]],
                                                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                                                                                                    (lit "v1")))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 248))],
                                                                          Lit (Word8 (n2w 3))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v4")))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 248))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 38)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 0)),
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
                                                                                                                      "v4")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 32))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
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
                                                                                                                          "v4")))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8 (n2w 248))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (Word8 (n2w 36)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 0)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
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
                                                                                                                                  "v4")))],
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
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                248))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.Or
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
                                                                                                                                              "v4")))],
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
                                                                                                                              (n2w
                                                                                                                                3))],
                                                                                                                      Lit
                                                                                                                        (Word8
                                                                                                                          (n2w
                                                                                                                            248))],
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
                                                                                                              (n2w 7))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                254)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]))))

/- HOL4: mipsProg_env_30 = write «mips_enc_arith_addoverflow» mips_enc_arith_addoverflow_v mipsProg_env_29 -/
def mipsProg_env_30 : sem_env v :=
  write (implode (lit "mips_enc_arith_addoverflow")) mips_enc_arith_addoverflow_v mipsProg_env_29

/- HOL4: mips_enc_arith_addcarry_v =
  Closure (merge_env mipsProg_env_30 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 8w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 43w);
                          Con (SOME (Short «::»))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 3w);
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                            Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 224w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                                         Lit (Word8 5w)]];
                                   App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                               Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 45w);
                                      Con (SOME (Short «::»))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 3w);
                                            App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                           Lit (Word8 3w)]; Lit (Word8 6w)]; Lit (Word8 3w)];
                                                  Lit (Word8 24w)]; Lit (Word8 3w)]];
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 224w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
                                               App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                              Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]; Lit (Word8 3w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 43w);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 3w);
                                                        App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 6w)]; Lit (Word8 3w)];
                                                              Lit (Word8 24w)]; Lit (Word8 3w)]];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith Or (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [Lit (Word8 224w);
                                                              App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith And (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 56w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 5w)]]; Lit (Word8 1w)];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 45w);
                                                              Con (SOME (Short «::»))
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 3w);
                                                                    App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith And (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                                Lit (Word8 6w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 24w)]; Lit (Word8 3w)]];
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith And (WordT W8))
                                                                         [Lit (Word8 224w);
                                                                          App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (Arith (Shift Lsr) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v1»)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 56w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 5w)]];
                                                                       Lit (Word8 1w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 8w);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 43w);
                                                                          Con (SOME (Short «::»))
                                                                            [App (Arith And (WordT W8))
                                                                               [Lit (Word8 3w);
                                                                                App (Arith (Shift Lsr) (WordT W8))
                                                                                  [App (Arith And (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsr) (WordT W8))
                                                                                           [App
                                                                                              (Arith (Shift Lsl)
                                                                                                 (WordT W8))
                                                                                              [App
                                                                                                 (FromTo IntT (WordT W8))
                                                                                                 [Var (Short «v4»)];
                                                                                               Lit (Word8 3w)];
                                                                                            Lit (Word8 6w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 24w)]; Lit (Word8 3w)]];
                                                                             Con (SOME (Short «::»))
                                                                               [App (Arith Or (WordT W8))
                                                                                  [App (Arith And (WordT W8))
                                                                                     [Lit (Word8 224w);
                                                                                      App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsr) (WordT W8))
                                                                                           [App (Arith And (WordT W8))
                                                                                              [App
                                                                                                 (Arith (Shift Lsl)
                                                                                                    (WordT W8))
                                                                                                 [App
                                                                                                    (Arith (Shift Lsr)
                                                                                                       (WordT W8))
                                                                                                    [App
                                                                                                       (Arith
                                                                                                          (Shift Lsl)
                                                                                                          (WordT W8))
                                                                                                       [App
                                                                                                          (FromTo IntT
                                                                                                             (WordT W8))
                                                                                                          [Var
                                                                                                             (Short «v4»)];
                                                                                                        Lit (Word8 3w)];
                                                                                                     Lit (Word8 3w)];
                                                                                                  Lit (Word8 3w)];
                                                                                               Lit (Word8 56w)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 5w)]];
                                                                                   Lit (Word8 1w)];
                                                                                Con (SOME (Short «::»))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (Arith (Shift Lsr) (WordT W8))
                                                                                        [App (Arith And (WordT W8))
                                                                                           [App
                                                                                              (Arith (Shift Lsl)
                                                                                                 (WordT W8))
                                                                                              [App
                                                                                                 (Arith (Shift Lsr)
                                                                                                    (WordT W8))
                                                                                                 [App
                                                                                                    (Arith (Shift Lsl)
                                                                                                       (WordT W8))
                                                                                                    [App
                                                                                                       (FromTo IntT
                                                                                                          (WordT W8))
                                                                                                       [Var (Short «v4»)];
                                                                                                     Lit (Word8 3w)];
                                                                                                  Lit (Word8 3w)];
                                                                                               Lit (Word8 3w)];
                                                                                            Lit (Word8 248w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 3w)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Word8 37w);
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]])))) -/
def mips_enc_arith_addcarry_v : v :=
  Closure (merge_env mipsProg_env_30 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 248))],
                      Lit (Word8 (n2w 3))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 8)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 43)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 3)),
                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v2")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [Lit (Word8 (n2w 224)),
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
                                                      Lit (Word8 (n2w 56))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))]],
                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v3")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                  Lit (Word8 (n2w 248))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 45)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 3)),
                                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v1")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [Lit (Word8 (n2w 224)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith ast.And (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 56))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 5))]],
                                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 248))],
                                                          Lit (Word8 (n2w 3))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v4")))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 248))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 43)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 3)),
                                                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 6))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 24))],
                                                                      Lit (Word8 (n2w 3))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [Lit (Word8 (n2w 224)),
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
                                                                                                              "v1")))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 56))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 5))]],
                                                                      Lit (Word8 (n2w 1))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v1")))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 248))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 45)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App (ast.Arith ast.And (WordT W8))
                                                                                [Lit (Word8 (n2w 3)),
                                                                                  App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W8))
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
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
                                                                                                                  "v1")))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 6))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 24))],
                                                                                      Lit (Word8 (n2w 3))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [Lit (Word8 (n2w 224)),
                                                                                          App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [App
                                                                                                    (ast.Arith ast.And
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
                                                                                                          (WordT W8))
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
                                                                                                        (Word8
                                                                                                          (n2w 56))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 5))]],
                                                                                      Lit (Word8 (n2w 1))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 8)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (Word8 (n2w 43)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W8))
                                                                                                [Lit (Word8 (n2w 3)),
                                                                                                  App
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
                                                                                                                                  "v4")))],
                                                                                                                      Lit
                                                                                                                        (Word8
                                                                                                                          (n2w
                                                                                                                            3))],
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        6))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                24))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [App
                                                                                                    (ast.Arith ast.Or
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W8))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                224)),
                                                                                                          App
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
                                                                                                                                              "v4")))],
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
                                                                                                                              (n2w
                                                                                                                                3))],
                                                                                                                      Lit
                                                                                                                        (Word8
                                                                                                                          (n2w
                                                                                                                            56))],
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        3))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    5))]],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 1))],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
                                                                                                          (WordT W8))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              (ast.Shift
                                                                                                                Lsr)
                                                                                                              (WordT
                                                                                                                W8))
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
                                                                                                                                          "v4")))],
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
                                                                                                                          (n2w
                                                                                                                            3))],
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        248))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w 37)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]))))

/- HOL4: mipsProg_env_31 = write «mips_enc_arith_addcarry» mips_enc_arith_addcarry_v mipsProg_env_30 -/
def mipsProg_env_31 : sem_env v :=
  write (implode (lit "mips_enc_arith_addcarry")) mips_enc_arith_addcarry_v mipsProg_env_30

/- HOL4: mips_enc_arith_longmul_v =
  Closure (merge_env mipsProg_env_31 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Short «::»))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 224w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                             Lit (Word8 5w)]];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 29w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 16w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                               Con (SOME (Short «::»)) [Lit (Word8 18w); Con (SOME (Short «[]»)) []]]]]]]]]]]]])))) -/
def mips_enc_arith_longmul_v : v :=
  Closure (merge_env mipsProg_env_31 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.And (WordT W8))
                [Lit (Word8 (n2w 3)),
                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 6))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 24))],
                      Lit (Word8 (n2w 3))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [Lit (Word8 (n2w 224)),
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
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 5))]],
                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 248))],
                          Lit (Word8 (n2w 3))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 29)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                  Lit (Word8 (n2w 248))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 16)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 0)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 0)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                  Lit (Word8 (n2w 248))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 18)),
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]))))

/- HOL4: mipsProg_env_32 = write «mips_enc_arith_longmul» mips_enc_arith_longmul_v mipsProg_env_31 -/
def mipsProg_env_32 : sem_env v :=
  write (implode (lit "mips_enc_arith_longmul")) mips_enc_arith_longmul_v mipsProg_env_31

/- HOL4: mips_enc_arith_longdiv_v =
  Closure (merge_env mipsProg_env_32 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Fun «v5»
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))))) -/
def mips_enc_arith_longdiv_v : v :=
  Closure (merge_env mipsProg_env_32 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))

/- HOL4: mipsProg_env_33 = write «mips_enc_arith_longdiv» mips_enc_arith_longdiv_v mipsProg_env_32 -/
def mipsProg_env_33 : sem_env v :=
  write (implode (lit "mips_enc_arith_longdiv")) mips_enc_arith_longdiv_v mipsProg_env_32

/- HOL4: mips_enc_arith_div_v =
  Closure (merge_env mipsProg_env_33 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith And (WordT W8))
                [Lit (Word8 3w);
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 224w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                          Lit (Word8 5w)]];
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 30w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                               Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                   Lit (Word8 3w)];
                                Con (SOME (Short «::»)) [Lit (Word8 18w); Con (SOME (Short «[]»)) []]]]]]]]]))) -/
def mips_enc_arith_div_v : v :=
  Closure (merge_env mipsProg_env_33 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.And (WordT W8))
              [Lit (Word8 (n2w 3)),
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 224)),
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
                                    Lit (Word8 (n2w 56))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 5))]],
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
                        Lit (Word8 (n2w 3))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 30)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                Lit (Word8 (n2w 248))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 18)),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])))

/- HOL4: mipsProg_env_34 = write «mips_enc_arith_div» mips_enc_arith_div_v mipsProg_env_33 -/
def mipsProg_env_34 : sem_env v :=
  write (implode (lit "mips_enc_arith_div")) mips_enc_arith_div_v mipsProg_env_33

/- HOL4: mips_enc_arith_ror_imm_v =
  Closure (merge_env mipsProg_env_34 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App (Test (Compare Lt) IntT)
                [Let (SOME «k») (Var (Short «v3»))
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                      (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Lit (IntLit 32)])
             (Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 7w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [Let (SOME «k») (Var (Short «v3»))
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                    (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                      Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]]; Lit (Word8 8w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 192w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [Let (SOME «k») (Var (Short «v3»))
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)])
                                                          (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                          (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 6w)]];
                             Lit (Word8 58w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)];
                                      App (Arith And (WordT W8))
                                        [Lit (Word8 7w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [Let (SOME «k»)
                                                             (App (Arith Sub IntT)
                                                                [Lit (IntLit 32);
                                                                 Let (SOME «k») (Var (Short «v3»))
                                                                   (If
                                                                      (App (Test (Compare Lt) IntT)
                                                                         [Var (Short «k»); Lit (IntLit 0)])
                                                                      (App (Arith Sub IntT)
                                                                         [Lit (IntLit 0); Var (Short «k»)])
                                                                      (Var (Short «k»)))])
                                                             (If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                                (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                                  Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 192w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [Let (SOME «k»)
                                                                   (App (Arith Sub IntT)
                                                                      [Lit (IntLit 32);
                                                                       Let (SOME «k») (Var (Short «v3»))
                                                                         (If
                                                                            (App (Test (Compare Lt) IntT)
                                                                               [Var (Short «k»); Lit (IntLit 0)])
                                                                            (App (Arith Sub IntT)
                                                                               [Lit (IntLit 0); Var (Short «k»)])
                                                                            (Var (Short «k»)))])
                                                                   (If
                                                                      (App (Test (Compare Lt) IntT)
                                                                         [Var (Short «k»); Lit (IntLit 0)])
                                                                      (Lit (IntLit 0)) (Var (Short «k»)))];
                                                              Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                     Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 6w)]];
                                         Lit (Word8 60w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 3w);
                                            App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                           Lit (Word8 3w)]; Lit (Word8 6w)]; Lit (Word8 3w)];
                                                  Lit (Word8 24w)]; Lit (Word8 3w)]];
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 224w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
                                               Lit (Word8 1w)];
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                               Con (SOME (Short «::»)) [Lit (Word8 37w); Con (SOME (Short «[]»)) []]]]]]]]]]]]])
             (If
                (App (Test Equal IntT)
                   [Let (SOME «k») (Var (Short «v3»))
                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                         (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Lit (IntLit 32)])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 8w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 62w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                               Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 60w);
                                         Con (SOME (Short «::»))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 3w);
                                               App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 3w)]; Lit (Word8 6w)]; Lit (Word8 3w)];
                                                     Lit (Word8 24w)]; Lit (Word8 3w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 224w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                              Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
                                                  Lit (Word8 1w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                  Con (SOME (Short «::»)) [Lit (Word8 37w); Con (SOME (Short «[]»)) []]]]]]]]]]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 7w);
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [Let (SOME «k»)
                                                    (App (Arith Sub IntT)
                                                       [Let (SOME «k») (Var (Short «v3»))
                                                          (If
                                                             (App (Test (Compare Lt) IntT)
                                                                [Var (Short «k»); Lit (IntLit 0)])
                                                             (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                             (Var (Short «k»))); Lit (IntLit 32)])
                                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Lit (Word8 3w)];
                                            Lit (Word8 5w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]];
                             Lit (Word8 8w)];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 192w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [Let (SOME «k»)
                                                          (App (Arith Sub IntT)
                                                             [Let (SOME «k») (Var (Short «v3»))
                                                                (If
                                                                   (App (Test (Compare Lt) IntT)
                                                                      [Var (Short «k»); Lit (IntLit 0)])
                                                                   (App (Arith Sub IntT)
                                                                      [Lit (IntLit 0); Var (Short «k»)])
                                                                   (Var (Short «k»))); Lit (IntLit 32)])
                                                          (If
                                                             (App (Test (Compare Lt) IntT)
                                                                [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                             (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                               Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 6w)]];
                                Lit (Word8 62w)];
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                               Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                           Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 7w);
                                            App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [Let (SOME «k»)
                                                                (App (Arith Sub IntT)
                                                                   [Lit (IntLit 64);
                                                                    Let (SOME «k») (Var (Short «v3»))
                                                                      (If
                                                                         (App (Test (Compare Lt) IntT)
                                                                            [Var (Short «k»); Lit (IntLit 0)])
                                                                         (App (Arith Sub IntT)
                                                                            [Lit (IntLit 0); Var (Short «k»)])
                                                                         (Var (Short «k»)))])
                                                                (If
                                                                   (App (Test (Compare Lt) IntT)
                                                                      [Var (Short «k»); Lit (IntLit 0)])
                                                                   (Lit (IntLit 0)) (Var (Short «k»)))]; Lit (Word8 3w)];
                                                        Lit (Word8 5w)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                                               Lit (Word8 3w)]]];
                                      Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 192w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                   [Let (SOME «k»)
                                                                      (App (Arith Sub IntT)
                                                                         [Lit (IntLit 64);
                                                                          Let (SOME «k») (Var (Short «v3»))
                                                                            (If
                                                                               (App (Test (Compare Lt) IntT)
                                                                                  [Var (Short «k»); Lit (IntLit 0)])
                                                                               (App (Arith Sub IntT)
                                                                                  [Lit (IntLit 0); Var (Short «k»)])
                                                                               (Var (Short «k»)))])
                                                                      (If
                                                                         (App (Test (Compare Lt) IntT)
                                                                            [Var (Short «k»); Lit (IntLit 0)])
                                                                         (Lit (IntLit 0)) (Var (Short «k»)))];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 6w)]];
                                            Lit (Word8 56w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 3w);
                                               App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 3w)]; Lit (Word8 6w)]; Lit (Word8 3w)];
                                                     Lit (Word8 24w)]; Lit (Word8 3w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 224w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                              Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
                                                  Lit (Word8 1w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                  Con (SOME (Short «::»)) [Lit (Word8 37w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))))) -/
def mips_enc_arith_ror_imm_v : v :=
  Closure (merge_env mipsProg_env_34 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App (ast.Test (Compare Lt) IntT)
            [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                (If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (App (ast.Arith ast.Sub IntT)
                    [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                  (Ident («namespace».Short (implode (lit "k"))))),
              Lit (IntLit (int_of_num 32))])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 248))],
                      Lit (Word8 (n2w 3))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 7)),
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
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))]],
                          Lit (Word8 (n2w 8))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 192)),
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
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 24))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 6))]],
                              Lit (Word8 (n2w 58))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                          Lit (Word8 (n2w 248))],
                                      Lit (Word8 (n2w 3))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                      Lit (Word8 (n2w 248))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 7)),
                                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Let (some (implode (lit "k")))
                                                                        (App (ast.Arith ast.Sub IntT)
                                                                          [Lit (IntLit (int_of_num 32)),
                                                                            Let (some (implode (lit "k")))
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3"))))
                                                                              (If
                                                                                (App (ast.Test (Compare Lt) IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "k"))),
                                                                                    Lit (IntLit (int_of_num 0))])
                                                                                (App (ast.Arith ast.Sub IntT)
                                                                                  [Lit (IntLit (int_of_num 0)),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "k")))])
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "k")))))])
                                                                        (If
                                                                          (App (ast.Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short (implode (lit "k"))),
                                                                              Lit (IntLit (int_of_num 0))])
                                                                          (Lit (IntLit (int_of_num 0)))
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "k")))))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 5))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 56))],
                                                  Lit (Word8 (n2w 3))]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 192)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [Let (some (implode (lit "k")))
                                                                                (App (ast.Arith ast.Sub IntT)
                                                                                  [Lit (IntLit (int_of_num 32)),
                                                                                    Let (some (implode (lit "k")))
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v3"))))
                                                                                      (If
                                                                                        (App
                                                                                          (ast.Test (Compare Lt) IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k"))),
                                                                                            Lit
                                                                                              (IntLit (int_of_num 0))])
                                                                                        (App (ast.Arith ast.Sub IntT)
                                                                                          [Lit (IntLit (int_of_num 0)),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k")))])
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k")))))])
                                                                                (If
                                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "k"))),
                                                                                      Lit (IntLit (int_of_num 0))])
                                                                                  (Lit (IntLit (int_of_num 0)))
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "k")))))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 24))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 6))]],
                                              Lit (Word8 (n2w 60))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 3)),
                                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v1")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [Lit (Word8 (n2w 224)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith ast.And (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 56))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 5))]],
                                                      Lit (Word8 (n2w 1))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 248))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 37)),
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]])
          (If
            (App (ast.Test ast.Equal IntT)
              [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                  (If
                    (App (ast.Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (App (ast.Arith ast.Sub IntT)
                      [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                    (Ident («namespace».Short (implode (lit "k"))))),
                Lit (IntLit (int_of_num 32))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
                        Lit (Word8 (n2w 3))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 8)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 62)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                            Lit (Word8 (n2w 248))],
                                        Lit (Word8 (n2w 3))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                    Lit (Word8 (n2w 248))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 60)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 3)),
                                                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v1")))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 6))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 24))],
                                                        Lit (Word8 (n2w 3))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith ast.Or (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [Lit (Word8 (n2w 224)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v1")))],
                                                                                    Lit (Word8 (n2w 3))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 56))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 5))]],
                                                        Lit (Word8 (n2w 1))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 248))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 3))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 37)),
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]]]]]]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
                        Lit (Word8 (n2w 3))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 7)),
                                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Let (some (implode (lit "k")))
                                                          (App (ast.Arith ast.Sub IntT)
                                                            [Let (some (implode (lit "k")))
                                                                (Ident («namespace».Short (implode (lit "v3"))))
                                                                (If
                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                                      Lit (IntLit (int_of_num 0))])
                                                                  (App (ast.Arith ast.Sub IntT)
                                                                    [Lit (IntLit (int_of_num 0)),
                                                                      Ident («namespace».Short (implode (lit "k")))])
                                                                  (Ident («namespace».Short (implode (lit "k"))))),
                                                              Lit (IntLit (int_of_num 32))])
                                                          (If
                                                            (App (ast.Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "k"))),
                                                                Lit (IntLit (int_of_num 0))])
                                                            (Lit (IntLit (int_of_num 0)))
                                                            (Ident («namespace».Short (implode (lit "k")))))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 5))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 56))],
                                    Lit (Word8 (n2w 3))]],
                            Lit (Word8 (n2w 8))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 192)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Let (some (implode (lit "k")))
                                                                  (App (ast.Arith ast.Sub IntT)
                                                                    [Let (some (implode (lit "k")))
                                                                        (Ident («namespace».Short (implode (lit "v3"))))
                                                                        (If
                                                                          (App (ast.Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short (implode (lit "k"))),
                                                                              Lit (IntLit (int_of_num 0))])
                                                                          (App (ast.Arith ast.Sub IntT)
                                                                            [Lit (IntLit (int_of_num 0)),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "k")))])
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "k"))))),
                                                                      Lit (IntLit (int_of_num 32))])
                                                                  (If
                                                                    (App (ast.Test (Compare Lt) IntT)
                                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                                        Lit (IntLit (int_of_num 0))])
                                                                    (Lit (IntLit (int_of_num 0)))
                                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 24))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 6))]],
                                Lit (Word8 (n2w 62))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                            Lit (Word8 (n2w 248))],
                                        Lit (Word8 (n2w 3))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                        Lit (Word8 (n2w 248))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 3))],
                                            App (ast.Arith ast.And (WordT W8))
                                              [Lit (Word8 (n2w 7)),
                                                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Let (some (implode (lit "k")))
                                                                          (App (ast.Arith ast.Sub IntT)
                                                                            [Lit (IntLit (int_of_num 64)),
                                                                              Let (some (implode (lit "k")))
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3"))))
                                                                                (If
                                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "k"))),
                                                                                      Lit (IntLit (int_of_num 0))])
                                                                                  (App (ast.Arith ast.Sub IntT)
                                                                                    [Lit (IntLit (int_of_num 0)),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "k")))])
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "k")))))])
                                                                          (If
                                                                            (App (ast.Test (Compare Lt) IntT)
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "k"))),
                                                                                Lit (IntLit (int_of_num 0))])
                                                                            (Lit (IntLit (int_of_num 0)))
                                                                            (Ident
                                                                              («namespace».Short
                                                                                (implode (lit "k")))))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 5))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 56))],
                                                    Lit (Word8 (n2w 3))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith ast.Or (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 192)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Let (some (implode (lit "k")))
                                                                                  (App (ast.Arith ast.Sub IntT)
                                                                                    [Lit (IntLit (int_of_num 64)),
                                                                                      Let (some (implode (lit "k")))
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3"))))
                                                                                        (If
                                                                                          (App
                                                                                            (ast.Test (Compare Lt) IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "k"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 0))])
                                                                                          (App (ast.Arith ast.Sub IntT)
                                                                                            [Lit
                                                                                                (IntLit (int_of_num 0)),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "k")))])
                                                                                          (Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "k")))))])
                                                                                  (If
                                                                                    (App (ast.Test (Compare Lt) IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k"))),
                                                                                        Lit (IntLit (int_of_num 0))])
                                                                                    (Lit (IntLit (int_of_num 0)))
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "k")))))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 24))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 6))]],
                                                Lit (Word8 (n2w 56))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 3)),
                                                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v1")))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 6))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 24))],
                                                        Lit (Word8 (n2w 3))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith ast.Or (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [Lit (Word8 (n2w 224)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v1")))],
                                                                                    Lit (Word8 (n2w 3))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 56))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 5))]],
                                                        Lit (Word8 (n2w 1))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 248))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 3))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 37)),
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]]]]]]]]])))))

/- HOL4: mipsProg_env_35 = write «mips_enc_arith_ror_imm» mips_enc_arith_ror_imm_v mipsProg_env_34 -/
def mipsProg_env_35 : sem_env v :=
  write (implode (lit "mips_enc_arith_ror_imm")) mips_enc_arith_ror_imm_v mipsProg_env_34

/- HOL4: mips_enc_arith_asr_imm_v =
  Closure (merge_env mipsProg_env_35 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App (Test (Compare Lt) IntT)
                [Let (SOME «k») (Var (Short «v3»))
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                      (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Lit (IntLit 32)])
             (Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)];
                          App (Arith And (WordT W8))
                            [Lit (Word8 7w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [Let (SOME «k») (Var (Short «v3»))
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                    (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                      Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 192w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [Let (SOME «k») (Var (Short «v3»))
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)])
                                                          (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                          (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 6w)]];
                             Lit (Word8 59w)]; Con (SOME (Short «[]»)) []]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)];
                          App (Arith And (WordT W8))
                            [Lit (Word8 7w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [Let (SOME «k»)
                                                 (App (Arith Sub IntT)
                                                    [Let (SOME «k») (Var (Short «v3»))
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)])
                                                          (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                          (Var (Short «k»))); Lit (IntLit 32)])
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (Lit (IntLit 0)) (Var (Short «k»)))]; Lit (Word8 3w)];
                                         Lit (Word8 5w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 192w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [Let (SOME «k»)
                                                       (App (Arith Sub IntT)
                                                          [Let (SOME «k») (Var (Short «v3»))
                                                             (If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «k»); Lit (IntLit 0)])
                                                                (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                                (Var (Short «k»))); Lit (IntLit 32)])
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                          (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 6w)]];
                             Lit (Word8 63w)]; Con (SOME (Short «[]»)) []]]]])))) -/
def mips_enc_arith_asr_imm_v : v :=
  Closure (merge_env mipsProg_env_35 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App (ast.Test (Compare Lt) IntT)
            [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                (If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (App (ast.Arith ast.Sub IntT)
                    [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                  (Ident («namespace».Short (implode (lit "k"))))),
              Lit (IntLit (int_of_num 32))])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 248))],
                      Lit (Word8 (n2w 3))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 7)),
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
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 192)),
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
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 24))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 6))]],
                              Lit (Word8 (n2w 59))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 248))],
                      Lit (Word8 (n2w 3))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 7)),
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Let (some (implode (lit "k")))
                                                        (App (ast.Arith ast.Sub IntT)
                                                          [Let (some (implode (lit "k")))
                                                              (Ident («namespace».Short (implode (lit "v3"))))
                                                              (If
                                                                (App (ast.Test (Compare Lt) IntT)
                                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                                    Lit (IntLit (int_of_num 0))])
                                                                (App (ast.Arith ast.Sub IntT)
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Ident («namespace».Short (implode (lit "k")))])
                                                                (Ident («namespace».Short (implode (lit "k"))))),
                                                            Lit (IntLit (int_of_num 32))])
                                                        (If
                                                          (App (ast.Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 192)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Let (some (implode (lit "k")))
                                                                (App (ast.Arith ast.Sub IntT)
                                                                  [Let (some (implode (lit "k")))
                                                                      (Ident («namespace».Short (implode (lit "v3"))))
                                                                      (If
                                                                        (App (ast.Test (Compare Lt) IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "k"))),
                                                                            Lit (IntLit (int_of_num 0))])
                                                                        (App (ast.Arith ast.Sub IntT)
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "k")))])
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "k"))))),
                                                                    Lit (IntLit (int_of_num 32))])
                                                                (If
                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                                      Lit (IntLit (int_of_num 0))])
                                                                  (Lit (IntLit (int_of_num 0)))
                                                                  (Ident («namespace».Short (implode (lit "k")))))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 24))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 6))]],
                              Lit (Word8 (n2w 63))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: mipsProg_env_36 = write «mips_enc_arith_asr_imm» mips_enc_arith_asr_imm_v mipsProg_env_35 -/
def mipsProg_env_36 : sem_env v :=
  write (implode (lit "mips_enc_arith_asr_imm")) mips_enc_arith_asr_imm_v mipsProg_env_35

/- HOL4: mips_enc_arith_lsr_imm_v =
  Closure (merge_env mipsProg_env_36 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App (Test (Compare Lt) IntT)
                [Let (SOME «k») (Var (Short «v3»))
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                      (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Lit (IntLit 32)])
             (Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)];
                          App (Arith And (WordT W8))
                            [Lit (Word8 7w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [Let (SOME «k») (Var (Short «v3»))
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                    (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                      Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 192w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [Let (SOME «k») (Var (Short «v3»))
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)])
                                                          (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                          (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 6w)]];
                             Lit (Word8 58w)]; Con (SOME (Short «[]»)) []]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)];
                          App (Arith And (WordT W8))
                            [Lit (Word8 7w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [Let (SOME «k»)
                                                 (App (Arith Sub IntT)
                                                    [Let (SOME «k») (Var (Short «v3»))
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)])
                                                          (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                          (Var (Short «k»))); Lit (IntLit 32)])
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (Lit (IntLit 0)) (Var (Short «k»)))]; Lit (Word8 3w)];
                                         Lit (Word8 5w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 192w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [Let (SOME «k»)
                                                       (App (Arith Sub IntT)
                                                          [Let (SOME «k») (Var (Short «v3»))
                                                             (If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «k»); Lit (IntLit 0)])
                                                                (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                                (Var (Short «k»))); Lit (IntLit 32)])
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                          (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 6w)]];
                             Lit (Word8 62w)]; Con (SOME (Short «[]»)) []]]]])))) -/
def mips_enc_arith_lsr_imm_v : v :=
  Closure (merge_env mipsProg_env_36 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App (ast.Test (Compare Lt) IntT)
            [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                (If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (App (ast.Arith ast.Sub IntT)
                    [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                  (Ident («namespace».Short (implode (lit "k"))))),
              Lit (IntLit (int_of_num 32))])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 248))],
                      Lit (Word8 (n2w 3))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 7)),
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
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 192)),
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
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 24))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 6))]],
                              Lit (Word8 (n2w 58))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 248))],
                      Lit (Word8 (n2w 3))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 7)),
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Let (some (implode (lit "k")))
                                                        (App (ast.Arith ast.Sub IntT)
                                                          [Let (some (implode (lit "k")))
                                                              (Ident («namespace».Short (implode (lit "v3"))))
                                                              (If
                                                                (App (ast.Test (Compare Lt) IntT)
                                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                                    Lit (IntLit (int_of_num 0))])
                                                                (App (ast.Arith ast.Sub IntT)
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Ident («namespace».Short (implode (lit "k")))])
                                                                (Ident («namespace».Short (implode (lit "k"))))),
                                                            Lit (IntLit (int_of_num 32))])
                                                        (If
                                                          (App (ast.Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 192)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Let (some (implode (lit "k")))
                                                                (App (ast.Arith ast.Sub IntT)
                                                                  [Let (some (implode (lit "k")))
                                                                      (Ident («namespace».Short (implode (lit "v3"))))
                                                                      (If
                                                                        (App (ast.Test (Compare Lt) IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "k"))),
                                                                            Lit (IntLit (int_of_num 0))])
                                                                        (App (ast.Arith ast.Sub IntT)
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "k")))])
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "k"))))),
                                                                    Lit (IntLit (int_of_num 32))])
                                                                (If
                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                                      Lit (IntLit (int_of_num 0))])
                                                                  (Lit (IntLit (int_of_num 0)))
                                                                  (Ident («namespace».Short (implode (lit "k")))))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 24))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 6))]],
                              Lit (Word8 (n2w 62))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: mipsProg_env_37 = write «mips_enc_arith_lsr_imm» mips_enc_arith_lsr_imm_v mipsProg_env_36 -/
def mipsProg_env_37 : sem_env v :=
  write (implode (lit "mips_enc_arith_lsr_imm")) mips_enc_arith_lsr_imm_v mipsProg_env_36

/- HOL4: mips_enc_arith_lsl_imm_v =
  Closure (merge_env mipsProg_env_37 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App (Test (Compare Lt) IntT)
                [Let (SOME «k») (Var (Short «v3»))
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                      (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Lit (IntLit 32)])
             (Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)];
                          App (Arith And (WordT W8))
                            [Lit (Word8 7w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [Let (SOME «k») (Var (Short «v3»))
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                    (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                      Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 192w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [Let (SOME «k») (Var (Short «v3»))
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)])
                                                          (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                          (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 6w)]];
                             Lit (Word8 56w)]; Con (SOME (Short «[]»)) []]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)];
                          App (Arith And (WordT W8))
                            [Lit (Word8 7w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [Let (SOME «k»)
                                                 (App (Arith Sub IntT)
                                                    [Let (SOME «k») (Var (Short «v3»))
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)])
                                                          (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                          (Var (Short «k»))); Lit (IntLit 32)])
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (Lit (IntLit 0)) (Var (Short «k»)))]; Lit (Word8 3w)];
                                         Lit (Word8 5w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 192w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [Let (SOME «k»)
                                                       (App (Arith Sub IntT)
                                                          [Let (SOME «k») (Var (Short «v3»))
                                                             (If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «k»); Lit (IntLit 0)])
                                                                (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                                (Var (Short «k»))); Lit (IntLit 32)])
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                          (Var (Short «k»)))]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 6w)]];
                             Lit (Word8 60w)]; Con (SOME (Short «[]»)) []]]]])))) -/
def mips_enc_arith_lsl_imm_v : v :=
  Closure (merge_env mipsProg_env_37 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App (ast.Test (Compare Lt) IntT)
            [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                (If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (App (ast.Arith ast.Sub IntT)
                    [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                  (Ident («namespace».Short (implode (lit "k"))))),
              Lit (IntLit (int_of_num 32))])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 248))],
                      Lit (Word8 (n2w 3))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 7)),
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
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 192)),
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
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 24))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 6))]],
                              Lit (Word8 (n2w 56))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 248))],
                      Lit (Word8 (n2w 3))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 7)),
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Let (some (implode (lit "k")))
                                                        (App (ast.Arith ast.Sub IntT)
                                                          [Let (some (implode (lit "k")))
                                                              (Ident («namespace».Short (implode (lit "v3"))))
                                                              (If
                                                                (App (ast.Test (Compare Lt) IntT)
                                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                                    Lit (IntLit (int_of_num 0))])
                                                                (App (ast.Arith ast.Sub IntT)
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Ident («namespace».Short (implode (lit "k")))])
                                                                (Ident («namespace».Short (implode (lit "k"))))),
                                                            Lit (IntLit (int_of_num 32))])
                                                        (If
                                                          (App (ast.Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 192)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Let (some (implode (lit "k")))
                                                                (App (ast.Arith ast.Sub IntT)
                                                                  [Let (some (implode (lit "k")))
                                                                      (Ident («namespace».Short (implode (lit "v3"))))
                                                                      (If
                                                                        (App (ast.Test (Compare Lt) IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "k"))),
                                                                            Lit (IntLit (int_of_num 0))])
                                                                        (App (ast.Arith ast.Sub IntT)
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "k")))])
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "k"))))),
                                                                    Lit (IntLit (int_of_num 32))])
                                                                (If
                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                                      Lit (IntLit (int_of_num 0))])
                                                                  (Lit (IntLit (int_of_num 0)))
                                                                  (Ident («namespace».Short (implode (lit "k")))))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 24))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 6))]],
                              Lit (Word8 (n2w 60))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: mipsProg_env_38 = write «mips_enc_arith_lsl_imm» mips_enc_arith_lsl_imm_v mipsProg_env_37 -/
def mipsProg_env_38 : sem_env v :=
  write (implode (lit "mips_enc_arith_lsl_imm")) mips_enc_arith_lsl_imm_v mipsProg_env_37

/- HOL4: mips_enc_arith_ror_reg_v =
  Closure (merge_env mipsProg_env_38 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [Lit (Word8 52w);
              Con (SOME (Short «::»))
                [Lit (Word8 30w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 64w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 3w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                Lit (Word8 192w)];
                             Con (SOME (Short «::»))
                               [Lit (Word8 240w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 47w);
                                   Con (SOME (Short «::»))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 3w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
                                      Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 224w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
                                            App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                           Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]; Lit (Word8 3w)]];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 8w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 22w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 3w);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith Or (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                              Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 192w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith And (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 20w);
                                                           Con (SOME (Short «::»))
                                                             [App (Arith And (WordT W8))
                                                                [Lit (Word8 3w);
                                                                 App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith And (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 6w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 24w)]; Lit (Word8 3w)]];
                                                              Con (SOME (Short «::»))
                                                                [App (Arith Or (WordT W8))
                                                                   [App (Arith And (WordT W8))
                                                                      [Lit (Word8 224w);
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
                                                                                Lit (Word8 56w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 5w)]]; Lit (Word8 1w)];
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (Arith (Shift Lsr) (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v1»)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 248w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 37w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]))) -/
def mips_enc_arith_ror_reg_v : v :=
  Closure (merge_env mipsProg_env_38 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 52)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 30)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 64)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 3)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith ast.Or (WordT W8))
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
                                            Lit (Word8 (n2w 248))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 192))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 240)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 47)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [Lit (Word8 (n2w 3)),
                                                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 6))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 24))],
                                                    Lit (Word8 (n2w 3))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith ast.Or (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [Lit (Word8 (n2w 224)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 56))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 5))]],
                                                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 248))],
                                                        Lit (Word8 (n2w 3))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 8)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 22)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 3)),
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
                                                                                                (implode (lit "v2")))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Lit (Word8 (n2w 3))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 248))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 192))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                Lit (Word8 (n2w 248))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (Word8 (n2w 20)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [App (ast.Arith ast.And (WordT W8))
                                                                              [Lit (Word8 (n2w 3)),
                                                                                App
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
                                                                                                                "v1")))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
                                                                                                Lit (Word8 (n2w 6))],
                                                                                            Lit (Word8 (n2w 3))],
                                                                                        Lit (Word8 (n2w 24))],
                                                                                    Lit (Word8 (n2w 3))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [App (ast.Arith ast.Or (WordT W8))
                                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                                      [Lit (Word8 (n2w 224)),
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
                                                                                                      (Word8 (n2w 56))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 5))]],
                                                                                    Lit (Word8 (n2w 1))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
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
                                                                                                Lit (Word8 (n2w 248))],
                                                                                            Lit (Word8 (n2w 3))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (Word8 (n2w 37)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]]])))

/- HOL4: mipsProg_env_39 = write «mips_enc_arith_ror_reg» mips_enc_arith_ror_reg_v mipsProg_env_38 -/
def mipsProg_env_39 : sem_env v :=
  write (implode (lit "mips_enc_arith_ror_reg")) mips_enc_arith_ror_reg_v mipsProg_env_38

/- HOL4: mipsProg_env_40 =
  write_cons «Srlv» (1,TypeStamp «Srlv» 73 14)
    (write_cons «Srl» (1,TypeStamp «Srl» 73 13)
       (write_cons «Srav» (1,TypeStamp «Srav» 73 12)
          (write_cons «Sra» (1,TypeStamp «Sra» 73 11)
             (write_cons «Sllv» (1,TypeStamp «Sllv» 73 10)
                (write_cons «Sll» (1,TypeStamp «Sll» 73 9)
                   (write_cons «Dsrlv» (1,TypeStamp «Dsrlv» 73 8)
                      (write_cons «Dsrl32» (1,TypeStamp «Dsrl32» 73 7)
                         (write_cons «Dsrl» (1,TypeStamp «Dsrl» 73 6)
                            (write_cons «Dsrav» (1,TypeStamp «Dsrav» 73 5)
                               (write_cons «Dsra32» (1,TypeStamp «Dsra32» 73 4)
                                  (write_cons «Dsra» (1,TypeStamp «Dsra» 73 3)
                                     (write_cons «Dsllv» (1,TypeStamp «Dsllv» 73 2)
                                        (write_cons «Dsll32» (1,TypeStamp «Dsll32» 73 1)
                                           (write_cons «Dsll» (1,TypeStamp «Dsll» 73 0) mipsProg_env_39)))))))))))))) -/
def mipsProg_env_40 : sem_env v :=
  write_cons (implode (lit "Srlv")) (1, TypeStamp (implode (lit "Srlv")) 73 14)
    (write_cons (implode (lit "Srl")) (1, TypeStamp (implode (lit "Srl")) 73 13)
      (write_cons (implode (lit "Srav")) (1, TypeStamp (implode (lit "Srav")) 73 12)
        (write_cons (implode (lit "Sra")) (1, TypeStamp (implode (lit "Sra")) 73 11)
          (write_cons (implode (lit "Sllv")) (1, TypeStamp (implode (lit "Sllv")) 73 10)
            (write_cons (implode (lit "Sll")) (1, TypeStamp (implode (lit "Sll")) 73 9)
              (write_cons (implode (lit "Dsrlv")) (1, TypeStamp (implode (lit "Dsrlv")) 73 8)
                (write_cons (implode (lit "Dsrl32")) (1, TypeStamp (implode (lit "Dsrl32")) 73 7)
                  (write_cons (implode (lit "Dsrl")) (1, TypeStamp (implode (lit "Dsrl")) 73 6)
                    (write_cons (implode (lit "Dsrav")) (1, TypeStamp (implode (lit "Dsrav")) 73 5)
                      (write_cons (implode (lit "Dsra32")) (1, TypeStamp (implode (lit "Dsra32")) 73 4)
                        (write_cons (implode (lit "Dsra")) (1, TypeStamp (implode (lit "Dsra")) 73 3)
                          (write_cons (implode (lit "Dsllv")) (1, TypeStamp (implode (lit "Dsllv")) 73 2)
                            (write_cons (implode (lit "Dsll32")) (1, TypeStamp (implode (lit "Dsll32")) 73 1)
                              (write_cons (implode (lit "Dsll")) (1, TypeStamp (implode (lit "Dsll")) 73 0)
                                mipsProg_env_39))))))))))))))

/- HOL4: mips_shv_v =
  Closure (merge_env mipsProg_env_40 (merge_env riscvProg_env_56 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],Fun «v1» (Con (SOME (Short «Dsllv»)) [Var (Short «v1»)]));
        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],Fun «v2» (Con (SOME (Short «Dsrlv»)) [Var (Short «v2»)]));
        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],Fun «v3» (Con (SOME (Short «Dsrav»)) [Var (Short «v3»)]));
        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],Fun «v4» (Con (SOME (Short «Dsrav»)) [Var (Short «v4»)]))]) -/
def mips_shv_v : v :=
  Closure (merge_env mipsProg_env_40 (merge_env riscvProg_env_56 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
          Fun (implode (lit "v1"))
            (Con (some («namespace».Short (implode (lit "Dsllv")))) [Ident («namespace».Short (implode (lit "v1")))])),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
          Fun (implode (lit "v2"))
            (Con (some («namespace».Short (implode (lit "Dsrlv")))) [Ident («namespace».Short (implode (lit "v2")))])),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
          Fun (implode (lit "v3"))
            (Con (some («namespace».Short (implode (lit "Dsrav")))) [Ident («namespace».Short (implode (lit "v3")))])),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
          Fun (implode (lit "v4"))
            (Con (some («namespace».Short (implode (lit "Dsrav")))) [Ident («namespace».Short (implode (lit "v4")))]))])

/- HOL4: mipsProg_env_41 = write «mips_shv» mips_shv_v mipsProg_env_40 -/
def mipsProg_env_41 : sem_env v := write (implode (lit "mips_shv")) mips_shv_v mipsProg_env_40

end mipsProg
