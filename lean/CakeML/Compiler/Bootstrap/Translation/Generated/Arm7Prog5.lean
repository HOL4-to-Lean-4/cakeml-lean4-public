import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog4
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm7Prog
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE ag32Prog_env_72)
open arm7_target (arm7_config arm7_enc)
open asm (AddCarry AddOverflow Addr Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Skip Store Store16 Store32 Store8 SubOverflow addr asm asm_config binop cmp fp inst memop reg_imm)
open ast (Andalso App Asr BoolT Compare Con FromTo Fun Ident If IntLit IntT Leq Let Lit Log Lsl Lsr Lt Mat Opapp Pcon Pvar Ror RoundDown StrLit W64 W8 Word64 Word8 WordT div_round exp lop op opb pat prim_type shift test word_size)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE WORD build_state no_change_refs)
open mlstring (implode mlstring)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open semanticPrimitives (Closure Conv ExnStamp Litv Refv TypeStamp W8array sem_env stamp state store_v v)

/- HOL4: arm7_enc_fpsub_v =
  Closure (merge_env arm7Prog_env_65 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 0xFF00000000w);
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 120w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]]]];
                                      Lit (Word64 3w)]; Lit (Word64 32w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 8w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                            Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 22w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 8w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                               Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 7w)];
                                      App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                       [App (Arith And (WordT W8))
                                                          [Lit (Word8 8w);
                                                           App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                  Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                         App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (FromTo (WordT W8) IntT)
                                                          [App (Arith And (WordT W8))
                                                             [Lit (Word8 120w);
                                                              App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                               Lit (Word64 12w)];
                                            App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                             [App (Arith And (WordT W8))
                                                                [Lit (Word8 120w);
                                                                 App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                    Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                     Lit (Word64 32w)]; Lit (Word64 16w)];
                                               Lit (Word64 0xEE300B4000000000w)]]]]]]]; Lit (Word64 32w)]]];
                 Lit (Word8 0w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFF00000000w);
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 120w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                           Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                         Lit (Word64 40w)]; Lit (Word64 32w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (FromTo (WordT W8) IntT)
                                                          [App (Arith And (WordT W8))
                                                             [Lit (Word8 8w);
                                                              App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                     Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 22w)];
                                            Lit (Word64 40w)]; Lit (Word64 32w)];
                                      App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                             [App (Arith And (WordT W8))
                                                                [Lit (Word8 8w);
                                                                 App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                        Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 7w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)];
                                         App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT)
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 8w);
                                                                    App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v3»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                           Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                                  Lit (Word64 40w)]; Lit (Word64 32w)];
                                            App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64))
                                                                [App (FromTo (WordT W8) IntT)
                                                                   [App (Arith And (WordT W8))
                                                                      [Lit (Word8 120w);
                                                                       App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                     Lit (Word64 40w)]; Lit (Word64 32w)];
                                               App (Arith Or (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                   [App (FromTo (WordT W8) IntT)
                                                                      [App (Arith And (WordT W8))
                                                                         [Lit (Word8 120w);
                                                                          App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                                                 Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
                                                        Lit (Word64 40w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xEE300B00000000w)]]]]]]]; Lit (Word64 32w)]]];
                    Lit (Word8 0w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                       [App (Arith And (WordT W8))
                                                          [Lit (Word8 120w);
                                                           App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                              Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                            Lit (Word64 48w)]; Lit (Word64 32w)];
                                      App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                             [App (Arith And (WordT W8))
                                                                [Lit (Word8 8w);
                                                                 App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                        Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 22w)];
                                               Lit (Word64 48w)]; Lit (Word64 32w)];
                                         App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT)
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 8w);
                                                                    App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                           Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 7w)];
                                                  Lit (Word64 48w)]; Lit (Word64 32w)];
                                            App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64))
                                                                [App (FromTo (WordT W8) IntT)
                                                                   [App (Arith And (WordT W8))
                                                                      [Lit (Word8 8w);
                                                                       App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v3»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                                     Lit (Word64 48w)]; Lit (Word64 32w)];
                                               App (Arith Or (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                   [App (FromTo (WordT W8) IntT)
                                                                      [App (Arith And (WordT W8))
                                                                         [Lit (Word8 120w);
                                                                          App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v1»)]; Lit (Word8 3w)]]]];
                                                                 Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                        Lit (Word64 48w)]; Lit (Word64 32w)];
                                                  App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64))
                                                                      [App (FromTo (WordT W8) IntT)
                                                                         [App (Arith And (WordT W8))
                                                                            [Lit (Word8 120w);
                                                                             App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                                                    Lit (Word64 3w)]; Lit (Word64 32w)];
                                                              Lit (Word64 16w)]; Lit (Word64 48w)]; Lit (Word64 32w)];
                                                     Lit (Word64 0xEE3000000000w)]]]]]]]; Lit (Word64 32w)]]];
                       Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xFF00000000w);
                                      App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (FromTo (WordT W8) IntT)
                                                          [App (Arith And (WordT W8))
                                                             [Lit (Word8 120w);
                                                              App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                 Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                               Lit (Word64 56w)]; Lit (Word64 32w)];
                                         App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT)
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 8w);
                                                                    App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                           Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 22w)];
                                                  Lit (Word64 56w)]; Lit (Word64 32w)];
                                            App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64))
                                                                [App (FromTo (WordT W8) IntT)
                                                                   [App (Arith And (WordT W8))
                                                                      [Lit (Word8 8w);
                                                                       App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 7w)];
                                                     Lit (Word64 56w)]; Lit (Word64 32w)];
                                               App (Arith Or (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                   [App (FromTo (WordT W8) IntT)
                                                                      [App (Arith And (WordT W8))
                                                                         [Lit (Word8 8w);
                                                                          App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v3»)]; Lit (Word8 3w)];
                                                                                Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                                 Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                                        Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64))
                                                                      [App (FromTo (WordT W8) IntT)
                                                                         [App (Arith And (WordT W8))
                                                                            [Lit (Word8 120w);
                                                                             App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v1»)]; Lit (Word8 3w)]]]];
                                                                    Lit (Word64 3w)]; Lit (Word64 32w)];
                                                              Lit (Word64 12w)]; Lit (Word64 56w)]; Lit (Word64 32w)];
                                                     App (Arith Or (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                         [App (FromTo (WordT W8) IntT)
                                                                            [App (Arith And (WordT W8))
                                                                               [Lit (Word8 120w);
                                                                                App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                                                       Lit (Word64 3w)]; Lit (Word64 32w)];
                                                                 Lit (Word64 16w)]; Lit (Word64 56w)]; Lit (Word64 32w)];
                                                        Lit (Word64 0xEE00000000w)]]]]]]]; Lit (Word64 32w)]]];
                          Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                       [App (Arith And (WordT W8))
                                                          [Lit (Word8 120w);
                                                           App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                            App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                             [App (Arith And (WordT W8))
                                                                [Lit (Word8 8w);
                                                                 App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                        Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                               App (Arith Or (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT)
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 8w);
                                                                    App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                           Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 22w)];
                                                  App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64))
                                                                [App (FromTo (WordT W8) IntT)
                                                                   [App (Arith And (WordT W8))
                                                                      [Lit (Word8 120w);
                                                                       App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                     Lit (Word64 0xEEB40BC000000000w)]]]]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT)
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 120w);
                                                                    App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                       Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                        Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
                                               App (Arith Or (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                   [App (FromTo (WordT W8) IntT)
                                                                      [App (Arith And (WordT W8))
                                                                         [Lit (Word8 8w);
                                                                          App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                                Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                                 Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                                        Lit (Word64 40w)]; Lit (Word64 32w)];
                                                  App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64))
                                                                      [App (FromTo (WordT W8) IntT)
                                                                         [App (Arith And (WordT W8))
                                                                            [Lit (Word8 8w);
                                                                             App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (Arith (Shift Lsr) (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v1»)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 7w)];
                                                                                Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                                 Lit (Word64 32w)]; Lit (Word64 22w)]; Lit (Word64 40w)];
                                                        Lit (Word64 32w)];
                                                     App (Arith Or (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                         [App (FromTo (WordT W8) IntT)
                                                                            [App (Arith And (WordT W8))
                                                                               [Lit (Word8 120w);
                                                                                App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v1»)]; Lit (Word8 3w)]]]];
                                                                       Lit (Word64 3w)]; Lit (Word64 32w)];
                                                                 Lit (Word64 12w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
                                                        Lit (Word64 0xEEB40B00000000w)]]]]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith Or (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64))
                                                                [App (FromTo (WordT W8) IntT)
                                                                   [App (Arith And (WordT W8))
                                                                      [Lit (Word8 120w);
                                                                       App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 48w)];
                                                     Lit (Word64 32w)];
                                                  App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64))
                                                                      [App (FromTo (WordT W8) IntT)
                                                                         [App (Arith And (WordT W8))
                                                                            [Lit (Word8 8w);
                                                                             App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (Arith (Shift Lsr) (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v1»)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 7w)];
                                                                                Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                                 Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 48w)];
                                                        Lit (Word64 32w)];
                                                     App (Arith Or (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                         [App (FromTo (WordT W8) IntT)
                                                                            [App (Arith And (WordT W8))
                                                                               [Lit (Word8 8w);
                                                                                App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (Arith (Shift Lsr) (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v1»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                                       Lit (Word64 3w)]; Lit (Word64 32w)];
                                                                 Lit (Word64 22w)]; Lit (Word64 48w)]; Lit (Word64 32w)];
                                                        App (Arith Or (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                               [App (Arith And (WordT W8))
                                                                                  [Lit (Word8 120w);
                                                                                   App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v1»)];
                                                                                      Lit (Word8 3w)]]]];
                                                                          Lit (Word64 3w)]; Lit (Word64 32w)];
                                                                    Lit (Word64 12w)]; Lit (Word64 48w)];
                                                              Lit (Word64 32w)]; Lit (Word64 0xEEB400000000w)]]]]];
                                            Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFF00000000w);
                                                  App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                   [App (FromTo (WordT W8) IntT)
                                                                      [App (Arith And (WordT W8))
                                                                         [Lit (Word8 120w);
                                                                          App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v1»)]; Lit (Word8 3w)]]]];
                                                                 Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 56w)];
                                                        Lit (Word64 32w)];
                                                     App (Arith Or (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                         [App (FromTo (WordT W8) IntT)
                                                                            [App (Arith And (WordT W8))
                                                                               [Lit (Word8 8w);
                                                                                App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (Arith (Shift Lsr) (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v1»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                                       Lit (Word64 3w)]; Lit (Word64 32w)];
                                                                 Lit (Word64 5w)]; Lit (Word64 56w)]; Lit (Word64 32w)];
                                                        App (Arith Or (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                               [App (Arith And (WordT W8))
                                                                                  [Lit (Word8 8w);
                                                                                   App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (Arith (Shift Lsr) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v1»)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 7w)];
                                                                                      Lit (Word8 3w)]]]];
                                                                          Lit (Word64 3w)]; Lit (Word64 32w)];
                                                                    Lit (Word64 22w)]; Lit (Word64 56w)];
                                                              Lit (Word64 32w)];
                                                           App (Arith Or (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [App (FromTo (WordT W8) IntT)
                                                                                  [App (Arith And (WordT W8))
                                                                                     [Lit (Word8 120w);
                                                                                      App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v1»)];
                                                                                         Lit (Word8 3w)]]]];
                                                                             Lit (Word64 3w)]; Lit (Word64 32w)];
                                                                       Lit (Word64 12w)]; Lit (Word64 56w)];
                                                                 Lit (Word64 32w)]; Lit (Word64 0xEE00000000w)]]]]];
                                               Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 16w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 250w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 241w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 238w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 63w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 203w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 77w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 108w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 0w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 192w);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Word8 224w);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 99w);
                                                                       Con (SOME (Short «::»))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [App (FromTo (WordT W64) IntT)
                                                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                                                     [App (Arith And (WordT W64))
                                                                                        [Lit (Word64 0xFF00000000w);
                                                                                         App (Arith Or (WordT W64))
                                                                                           [App
                                                                                              (Arith (Shift Lsl)
                                                                                                 (WordT W64))
                                                                                              [App
                                                                                                 (Arith (Shift Lsr)
                                                                                                    (WordT W64))
                                                                                                 [App
                                                                                                    (FromTo IntT
                                                                                                       (WordT W64))
                                                                                                    [App
                                                                                                       (FromTo
                                                                                                          (WordT W8)
                                                                                                          IntT)
                                                                                                       [App
                                                                                                          (Arith And
                                                                                                             (WordT W8))
                                                                                                          [Lit
                                                                                                             (Word8 120w);
                                                                                                           App
                                                                                                             (Arith
                                                                                                                (Shift
                                                                                                                   Lsl)
                                                                                                                (WordT
                                                                                                                   W8))
                                                                                                             [App
                                                                                                                (FromTo
                                                                                                                   IntT
                                                                                                                   (WordT
                                                                                                                      W8))
                                                                                                                [Var
                                                                                                                   (Short
                                                                                                                      «v1»)];
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                   3w)]]]];
                                                                                                  Lit (Word64 3w)];
                                                                                               Lit (Word64 32w)];
                                                                                            App (Arith Or (WordT W64))
                                                                                              [App
                                                                                                 (Arith (Shift Lsl)
                                                                                                    (WordT W64))
                                                                                                 [App
                                                                                                    (Arith (Shift Lsl)
                                                                                                       (WordT W64))
                                                                                                    [App
                                                                                                       (Arith
                                                                                                          (Shift Lsr)
                                                                                                          (WordT W64))
                                                                                                       [App
                                                                                                          (FromTo IntT
                                                                                                             (WordT W64))
                                                                                                          [App
                                                                                                             (FromTo
                                                                                                                (WordT
                                                                                                                   W8)
                                                                                                                IntT)
                                                                                                             [App
                                                                                                                (Arith
                                                                                                                   And
                                                                                                                   (WordT
                                                                                                                      W8))
                                                                                                                [Lit
                                                                                                                   (Word8
                                                                                                                      8w);
                                                                                                                 App
                                                                                                                   (Arith
                                                                                                                      (Shift
                                                                                                                         Lsl)
                                                                                                                      (WordT
                                                                                                                         W8))
                                                                                                                   [App
                                                                                                                      (Arith
                                                                                                                         (Shift
                                                                                                                            Lsr)
                                                                                                                         (WordT
                                                                                                                            W8))
                                                                                                                      [App
                                                                                                                         (Arith
                                                                                                                            (Shift
                                                                                                                               Lsl)
                                                                                                                            (WordT
                                                                                                                               W8))
                                                                                                                         [App
                                                                                                                            (FromTo
                                                                                                                               IntT
                                                                                                                               (WordT
                                                                                                                                  W8))
                                                                                                                            [Var
                                                                                                                               (Short
                                                                                                                                  «v1»)];
                                                                                                                          Lit
                                                                                                                            (Word8
                                                                                                                               3w)];
                                                                                                                       Lit
                                                                                                                         (Word8
                                                                                                                            7w)];
                                                                                                                    Lit
                                                                                                                      (Word8
                                                                                                                         3w)]]]];
                                                                                                        Lit (Word64 3w)];
                                                                                                     Lit (Word64 32w)];
                                                                                                  Lit (Word64 5w)];
                                                                                               Lit
                                                                                                 (Word64
                                                                                                    0x6C4CCB1000000000w)]]];
                                                                                      Lit (Word64 32w)]]];
                                                                             Lit (Word8 0w)];
                                                                          Con (SOME (Short «::»))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [App (FromTo (WordT W64) IntT)
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (Arith And (WordT W64))
                                                                                           [Lit (Word64 0xFF00000000w);
                                                                                            App (Arith Or (WordT W64))
                                                                                              [App
                                                                                                 (Arith (Shift Lsl)
                                                                                                    (WordT W64))
                                                                                                 [App
                                                                                                    (Arith (Shift Lsr)
                                                                                                       (WordT W64))
                                                                                                    [App
                                                                                                       (Arith
                                                                                                          (Shift Lsl)
                                                                                                          (WordT W64))
                                                                                                       [App
                                                                                                          (Arith
                                                                                                             (Shift Lsr)
                                                                                                             (WordT W64))
                                                                                                          [App
                                                                                                             (FromTo
                                                                                                                IntT
                                                                                                                (WordT
                                                                                                                   W64))
                                                                                                             [App
                                                                                                                (FromTo
                                                                                                                   (WordT
                                                                                                                      W8)
                                                                                                                   IntT)
                                                                                                                [App
                                                                                                                   (Arith
                                                                                                                      And
                                                                                                                      (WordT
                                                                                                                         W8))
                                                                                                                   [Lit
                                                                                                                      (Word8
                                                                                                                         120w);
                                                                                                                    App
                                                                                                                      (Arith
                                                                                                                         (Shift
                                                                                                                            Lsl)
                                                                                                                         (WordT
                                                                                                                            W8))
                                                                                                                      [App
                                                                                                                         (FromTo
                                                                                                                            IntT
                                                                                                                            (WordT
                                                                                                                               W8))
                                                                                                                         [Var
                                                                                                                            (Short
                                                                                                                               «v1»)];
                                                                                                                       Lit
                                                                                                                         (Word8
                                                                                                                            3w)]]]];
                                                                                                           Lit
                                                                                                             (Word64 3w)];
                                                                                                        Lit (Word64 32w)];
                                                                                                     Lit (Word64 40w)];
                                                                                                  Lit (Word64 32w)];
                                                                                               App
                                                                                                 (Arith Or (WordT W64))
                                                                                                 [App
                                                                                                    (Arith (Shift Lsl)
                                                                                                       (WordT W64))
                                                                                                    [App
                                                                                                       (Arith
                                                                                                          (Shift Lsr)
                                                                                                          (WordT W64))
                                                                                                       [App
                                                                                                          (Arith
                                                                                                             (Shift Lsl)
                                                                                                             (WordT W64))
                                                                                                          [App
                                                                                                             (Arith
                                                                                                                (Shift
                                                                                                                   Lsl)
                                                                                                                (WordT
                                                                                                                   W64))
                                                                                                             [App
                                                                                                                (Arith
                                                                                                                   (Shift
                                                                                                                      Lsr)
                                                                                                                   (WordT
                                                                                                                      W64))
                                                                                                                [App
                                                                                                                   (FromTo
                                                                                                                      IntT
                                                                                                                      (WordT
                                                                                                                         W64))
                                                                                                                   [App
                                                                                                                      (FromTo
                                                                                                                         (WordT
                                                                                                                            W8)
                                                                                                                         IntT)
                                                                                                                      [App
                                                                                                                         (Arith
                                                                                                                            And
                                                                                                                            (WordT
                                                                                                                               W8))
                                                                                                                         [Lit
                                                                                                                            (Word8
                                                                                                                               8w);
                                                                                                                          App
                                                                                                                            (Arith
                                                                                                                               (Shift
                                                                                                                                  Lsl)
                                                                                                                               (WordT
                                                                                                                                  W8))
                                                                                                                            [App
                                                                                                                               (Arith
                                                                                                                                  (Shift
                                                                                                                                     Lsr)
                                                                                                                                  (WordT
                                                                                                                                     W8))
                                                                                                                               [App
                                                                                                                                  (Arith
                                                                                                                                     (Shift
                                                                                                                                        Lsl)
                                                                                                                                     (WordT
                                                                                                                                        W8))
                                                                                                                                  [App
                                                                                                                                     (FromTo
                                                                                                                                        IntT
                                                                                                                                        (WordT
                                                                                                                                           W8))
                                                                                                                                     [Var
                                                                                                                                        (Short
                                                                                                                                           «v1»)];
                                                                                                                                   Lit
                                                                                                                                     (Word8
                                                                                                                                        3w)];
                                                                                                                                Lit
                                                                                                                                  (Word8
                                                                                                                                     7w)];
                                                                                                                             Lit
                                                                                                                               (Word8
                                                                                                                                  3w)]]]];
                                                                                                                 Lit
                                                                                                                   (Word64
                                                                                                                      3w)];
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                   32w)];
                                                                                                           Lit
                                                                                                             (Word64 5w)];
                                                                                                        Lit (Word64 40w)];
                                                                                                     Lit (Word64 32w)];
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                       0x6C4CCB00000000w)]]];
                                                                                         Lit (Word64 32w)]]];
                                                                                Lit (Word8 0w)];
                                                                             Con (SOME (Short «::»))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [App (FromTo (WordT W64) IntT)
                                                                                        [App
                                                                                           (Arith (Shift Lsr)
                                                                                              (WordT W64))
                                                                                           [App (Arith And (WordT W64))
                                                                                              [Lit
                                                                                                 (Word64 0xFF00000000w);
                                                                                               App
                                                                                                 (Arith Or (WordT W64))
                                                                                                 [App
                                                                                                    (Arith (Shift Lsl)
                                                                                                       (WordT W64))
                                                                                                    [App
                                                                                                       (Arith
                                                                                                          (Shift Lsr)
                                                                                                          (WordT W64))
                                                                                                       [App
                                                                                                          (Arith
                                                                                                             (Shift Lsl)
                                                                                                             (WordT W64))
                                                                                                          [App
                                                                                                             (Arith
                                                                                                                (Shift
                                                                                                                   Lsr)
                                                                                                                (WordT
                                                                                                                   W64))
                                                                                                             [App
                                                                                                                (FromTo
                                                                                                                   IntT
                                                                                                                   (WordT
                                                                                                                      W64))
                                                                                                                [App
                                                                                                                   (FromTo
                                                                                                                      (WordT
                                                                                                                         W8)
                                                                                                                      IntT)
                                                                                                                   [App
                                                                                                                      (Arith
                                                                                                                         And
                                                                                                                         (WordT
                                                                                                                            W8))
                                                                                                                      [Lit
                                                                                                                         (Word8
                                                                                                                            120w);
                                                                                                                       App
                                                                                                                         (Arith
                                                                                                                            (Shift
                                                                                                                               Lsl)
                                                                                                                            (WordT
                                                                                                                               W8))
                                                                                                                         [App
                                                                                                                            (FromTo
                                                                                                                               IntT
                                                                                                                               (WordT
                                                                                                                                  W8))
                                                                                                                            [Var
                                                                                                                               (Short
                                                                                                                                  «v1»)];
                                                                                                                          Lit
                                                                                                                            (Word8
                                                                                                                               3w)]]]];
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                   3w)];
                                                                                                           Lit
                                                                                                             (Word64 32w)];
                                                                                                        Lit (Word64 48w)];
                                                                                                     Lit (Word64 32w)];
                                                                                                  App
                                                                                                    (Arith Or
                                                                                                       (WordT W64))
                                                                                                    [App
                                                                                                       (Arith
                                                                                                          (Shift Lsl)
                                                                                                          (WordT W64))
                                                                                                       [App
                                                                                                          (Arith
                                                                                                             (Shift Lsr)
                                                                                                             (WordT W64))
                                                                                                          [App
                                                                                                             (Arith
                                                                                                                (Shift
                                                                                                                   Lsl)
                                                                                                                (WordT
                                                                                                                   W64))
                                                                                                             [App
                                                                                                                (Arith
                                                                                                                   (Shift
                                                                                                                      Lsl)
                                                                                                                   (WordT
                                                                                                                      W64))
                                                                                                                [App
                                                                                                                   (Arith
                                                                                                                      (Shift
                                                                                                                         Lsr)
                                                                                                                      (WordT
                                                                                                                         W64))
                                                                                                                   [App
                                                                                                                      (FromTo
                                                                                                                         IntT
                                                                                                                         (WordT
                                                                                                                            W64))
                                                                                                                      [App
                                                                                                                         (FromTo
                                                                                                                            (WordT
                                                                                                                               W8)
                                                                                                                            IntT)
                                                                                                                         [App
                                                                                                                            (Arith
                                                                                                                               And
                                                                                                                               (WordT
                                                                                                                                  W8))
                                                                                                                            [Lit
                                                                                                                               (Word8
                                                                                                                                  8w);
                                                                                                                             App
                                                                                                                               (Arith
                                                                                                                                  (Shift
                                                                                                                                     Lsl)
                                                                                                                                  (WordT
                                                                                                                                     W8))
                                                                                                                               [App
                                                                                                                                  (Arith
                                                                                                                                     (Shift
                                                                                                                                        Lsr)
                                                                                                                                     (WordT
                                                                                                                                        W8))
                                                                                                                                  [App
                                                                                                                                     (Arith
                                                                                                                                        (Shift
                                                                                                                                           Lsl)
                                                                                                                                        (WordT
                                                                                                                                           W8))
                                                                                                                                     [App
                                                                                                                                        (FromTo
                                                                                                                                           IntT
                                                                                                                                           (WordT
                                                                                                                                              W8))
                                                                                                                                        [Var
                                                                                                                                           (Short
                                                                                                                                              «v1»)];
                                                                                                                                      Lit
                                                                                                                                        (Word8
                                                                                                                                           3w)];
                                                                                                                                   Lit
                                                                                                                                     (Word8
                                                                                                                                        7w)];
                                                                                                                                Lit
                                                                                                                                  (Word8
                                                                                                                                     3w)]]]];
                                                                                                                    Lit
                                                                                                                      (Word64
                                                                                                                         3w)];
                                                                                                                 Lit
                                                                                                                   (Word64
                                                                                                                      32w)];
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                   5w)];
                                                                                                           Lit
                                                                                                             (Word64 48w)];
                                                                                                        Lit (Word64 32w)];
                                                                                                     Lit
                                                                                                       (Word64
                                                                                                          0x6C4C00000000w)]]];
                                                                                            Lit (Word64 32w)]]];
                                                                                   Lit (Word8 0w)];
                                                                                Con (SOME (Short «::»))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [App (FromTo (WordT W64) IntT)
                                                                                           [App
                                                                                              (Arith (Shift Lsr)
                                                                                                 (WordT W64))
                                                                                              [App
                                                                                                 (Arith And (WordT W64))
                                                                                                 [Lit
                                                                                                    (Word64
                                                                                                       0xFF00000000w);
                                                                                                  App
                                                                                                    (Arith Or
                                                                                                       (WordT W64))
                                                                                                    [App
                                                                                                       (Arith
                                                                                                          (Shift Lsl)
                                                                                                          (WordT W64))
                                                                                                       [App
                                                                                                          (Arith
                                                                                                             (Shift Lsr)
                                                                                                             (WordT W64))
                                                                                                          [App
                                                                                                             (Arith
                                                                                                                (Shift
                                                                                                                   Lsl)
                                                                                                                (WordT
                                                                                                                   W64))
                                                                                                             [App
                                                                                                                (Arith
                                                                                                                   (Shift
                                                                                                                      Lsr)
                                                                                                                   (WordT
                                                                                                                      W64))
                                                                                                                [App
                                                                                                                   (FromTo
                                                                                                                      IntT
                                                                                                                      (WordT
                                                                                                                         W64))
                                                                                                                   [App
                                                                                                                      (FromTo
                                                                                                                         (WordT
                                                                                                                            W8)
                                                                                                                         IntT)
                                                                                                                      [App
                                                                                                                         (Arith
                                                                                                                            And
                                                                                                                            (WordT
                                                                                                                               W8))
                                                                                                                         [Lit
                                                                                                                            (Word8
                                                                                                                               120w);
                                                                                                                          App
                                                                                                                            (Arith
                                                                                                                               (Shift
                                                                                                                                  Lsl)
                                                                                                                               (WordT
                                                                                                                                  W8))
                                                                                                                            [App
                                                                                                                               (FromTo
                                                                                                                                  IntT
                                                                                                                                  (WordT
                                                                                                                                     W8))
                                                                                                                               [Var
                                                                                                                                  (Short
                                                                                                                                     «v1»)];
                                                                                                                             Lit
                                                                                                                               (Word8
                                                                                                                                  3w)]]]];
                                                                                                                 Lit
                                                                                                                   (Word64
                                                                                                                      3w)];
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                   32w)];
                                                                                                           Lit
                                                                                                             (Word64 56w)];
                                                                                                        Lit (Word64 32w)];
                                                                                                     App
                                                                                                       (Arith Or
                                                                                                          (WordT W64))
                                                                                                       [App
                                                                                                          (Arith
                                                                                                             (Shift Lsl)
                                                                                                             (WordT W64))
                                                                                                          [App
                                                                                                             (Arith
                                                                                                                (Shift
                                                                                                                   Lsr)
                                                                                                                (WordT
                                                                                                                   W64))
                                                                                                             [App
                                                                                                                (Arith
                                                                                                                   (Shift
                                                                                                                      Lsl)
                                                                                                                   (WordT
                                                                                                                      W64))
                                                                                                                [App
                                                                                                                   (Arith
                                                                                                                      (Shift
                                                                                                                         Lsl)
                                                                                                                      (WordT
                                                                                                                         W64))
                                                                                                                   [App
                                                                                                                      (Arith
                                                                                                                         (Shift
                                                                                                                            Lsr)
                                                                                                                         (WordT
                                                                                                                            W64))
                                                                                                                      [App
                                                                                                                         (FromTo
                                                                                                                            IntT
                                                                                                                            (WordT
                                                                                                                               W64))
                                                                                                                         [App
                                                                                                                            (FromTo
                                                                                                                               (WordT
                                                                                                                                  W8)
                                                                                                                               IntT)
                                                                                                                            [App
                                                                                                                               (Arith
                                                                                                                                  And
                                                                                                                                  (WordT
                                                                                                                                     W8))
                                                                                                                               [Lit
                                                                                                                                  (Word8
                                                                                                                                     8w);
                                                                                                                                App
                                                                                                                                  (Arith
                                                                                                                                     (Shift
                                                                                                                                        Lsl)
                                                                                                                                     (WordT
                                                                                                                                        W8))
                                                                                                                                  [App
                                                                                                                                     (Arith
                                                                                                                                        (Shift
                                                                                                                                           Lsr)
                                                                                                                                        (WordT
                                                                                                                                           W8))
                                                                                                                                     [App
                                                                                                                                        (Arith
                                                                                                                                           (Shift
                                                                                                                                              Lsl)
                                                                                                                                           (WordT
                                                                                                                                              W8))
                                                                                                                                        [App
                                                                                                                                           (FromTo
                                                                                                                                              IntT
                                                                                                                                              (WordT
                                                                                                                                                 W8))
                                                                                                                                           [Var
                                                                                                                                              (Short
                                                                                                                                                 «v1»)];
                                                                                                                                         Lit
                                                                                                                                           (Word8
                                                                                                                                              3w)];
                                                                                                                                      Lit
                                                                                                                                        (Word8
                                                                                                                                           7w)];
                                                                                                                                   Lit
                                                                                                                                     (Word8
                                                                                                                                        3w)]]]];
                                                                                                                       Lit
                                                                                                                         (Word64
                                                                                                                            3w)];
                                                                                                                    Lit
                                                                                                                      (Word64
                                                                                                                         32w)];
                                                                                                                 Lit
                                                                                                                   (Word64
                                                                                                                      5w)];
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                   56w)];
                                                                                                           Lit
                                                                                                             (Word64 32w)];
                                                                                                        Lit
                                                                                                          (Word64
                                                                                                             0x6C00000000w)]]];
                                                                                               Lit (Word64 32w)]]];
                                                                                      Lit (Word8 0w)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Word8 63w);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (Word8 203w);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (Word8 93w);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit (Word8 108w);
                                                                                               Con (SOME (Short «[]»))
                                                                                                 []]]]]]]]]]]]]]]]]]]]]]]]]]]]]))) -/
def arm7_enc_fpsub_v : v :=
  Closure (merge_env arm7Prog_env_65 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
              [App (FromTo IntT (WordT W8))
                  [App (FromTo (WordT W64) IntT)
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [Lit (Word64 (n2w 1095216660480)),
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [Lit (Word8 (n2w 120)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v3")))],
                                                            Lit (Word8 (n2w 3))]]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [Lit (Word8 (n2w 8)),
                                                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 7))],
                                                                    Lit (Word8 (n2w 3))]]]],
                                                    Lit (Word64 (n2w 3))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 22))],
                                        App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [Lit (Word8 (n2w 8)),
                                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 7))],
                                                                        Lit (Word8 (n2w 3))]]]],
                                                        Lit (Word64 (n2w 3))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 7))],
                                            App (ast.Arith ast.Or (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [App (FromTo (WordT W8) IntT)
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [Lit (Word8 (n2w 8)),
                                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3")))],
                                                                                    Lit (Word8 (n2w 3))],
                                                                                Lit (Word8 (n2w 7))],
                                                                            Lit (Word8 (n2w 3))]]]],
                                                            Lit (Word64 (n2w 3))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 5))],
                                                App (ast.Arith ast.Or (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [App (FromTo (WordT W8) IntT)
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [Lit (Word8 (n2w 120)),
                                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                Lit (Word8 (n2w 3))]]]],
                                                                Lit (Word64 (n2w 3))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 12))],
                                                    App (ast.Arith ast.Or (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (FromTo IntT (WordT W64))
                                                                      [App (FromTo (WordT W8) IntT)
                                                                          [App (ast.Arith ast.And (WordT W8))
                                                                              [Lit (Word8 (n2w 120)),
                                                                                App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word8 (n2w 3))]]]],
                                                                    Lit (Word64 (n2w 3))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 16))],
                                                        Lit (Word64 (n2w 17163230549414772736))]]]]]]],
                            Lit (Word64 (n2w 32))]]],
                Lit (Word8 (n2w 0))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [Lit (Word8 (n2w 120)),
                                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3")))],
                                                                        Lit (Word8 (n2w 3))]]]],
                                                        Lit (Word64 (n2w 3))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 40))],
                                            Lit (Word64 (n2w 32))],
                                        App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [App (FromTo (WordT W8) IntT)
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [Lit (Word8 (n2w 8)),
                                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v1")))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Lit (Word8 (n2w 7))],
                                                                                Lit (Word8 (n2w 3))]]]],
                                                                Lit (Word64 (n2w 3))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 22))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))],
                                            App (ast.Arith ast.Or (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (FromTo IntT (WordT W64))
                                                                      [App (FromTo (WordT W8) IntT)
                                                                          [App (ast.Arith ast.And (WordT W8))
                                                                              [Lit (Word8 (n2w 8)),
                                                                                App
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
                                                                                                      (lit "v2")))],
                                                                                            Lit (Word8 (n2w 3))],
                                                                                        Lit (Word8 (n2w 7))],
                                                                                    Lit (Word8 (n2w 3))]]]],
                                                                    Lit (Word64 (n2w 3))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 7))],
                                                        Lit (Word64 (n2w 40))],
                                                    Lit (Word64 (n2w 32))],
                                                App (ast.Arith ast.Or (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [App (FromTo (WordT W8) IntT)
                                                                              [App (ast.Arith ast.And (WordT W8))
                                                                                  [Lit (Word8 (n2w 8)),
                                                                                    App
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
                                                                                        Lit (Word8 (n2w 3))]]]],
                                                                        Lit (Word64 (n2w 3))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 5))],
                                                            Lit (Word64 (n2w 40))],
                                                        Lit (Word64 (n2w 32))],
                                                    App (ast.Arith ast.Or (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [App (FromTo (WordT W8) IntT)
                                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                                      [Lit (Word8 (n2w 120)),
                                                                                        App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v1")))],
                                                                                            Lit (Word8 (n2w 3))]]]],
                                                                            Lit (Word64 (n2w 3))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 12))],
                                                                Lit (Word64 (n2w 40))],
                                                            Lit (Word64 (n2w 32))],
                                                        App (ast.Arith ast.Or (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [App (FromTo (WordT W8) IntT)
                                                                                      [App
                                                                                          (ast.Arith ast.And (WordT W8))
                                                                                          [Lit (Word8 (n2w 120)),
                                                                                            App
                                                                                              (ast.Arith (ast.Shift Lsl)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W8))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2")))],
                                                                                                Lit (Word8 (n2w 3))]]]],
                                                                                Lit (Word64 (n2w 3))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 16))],
                                                                    Lit (Word64 (n2w 40))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 67043868259909632))]]]]]]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 1095216660480)),
                                        App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [App (FromTo (WordT W8) IntT)
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [Lit (Word8 (n2w 120)),
                                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word8 (n2w 3))]]]],
                                                            Lit (Word64 (n2w 3))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 48))],
                                                Lit (Word64 (n2w 32))],
                                            App (ast.Arith ast.Or (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (FromTo IntT (WordT W64))
                                                                      [App (FromTo (WordT W8) IntT)
                                                                          [App (ast.Arith ast.And (WordT W8))
                                                                              [Lit (Word8 (n2w 8)),
                                                                                App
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
                                                                                        Lit (Word8 (n2w 7))],
                                                                                    Lit (Word8 (n2w 3))]]]],
                                                                    Lit (Word64 (n2w 3))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 22))],
                                                        Lit (Word64 (n2w 48))],
                                                    Lit (Word64 (n2w 32))],
                                                App (ast.Arith ast.Or (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [App (FromTo (WordT W8) IntT)
                                                                              [App (ast.Arith ast.And (WordT W8))
                                                                                  [Lit (Word8 (n2w 8)),
                                                                                    App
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
                                                                                            Lit (Word8 (n2w 7))],
                                                                                        Lit (Word8 (n2w 3))]]]],
                                                                        Lit (Word64 (n2w 3))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 7))],
                                                            Lit (Word64 (n2w 48))],
                                                        Lit (Word64 (n2w 32))],
                                                    App (ast.Arith ast.Or (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [App (FromTo (WordT W8) IntT)
                                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                                      [Lit (Word8 (n2w 8)),
                                                                                        App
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
                                                                                                Lit (Word8 (n2w 7))],
                                                                                            Lit (Word8 (n2w 3))]]]],
                                                                            Lit (Word64 (n2w 3))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 5))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 32))],
                                                        App (ast.Arith ast.Or (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [App (FromTo (WordT W8) IntT)
                                                                                      [App
                                                                                          (ast.Arith ast.And (WordT W8))
                                                                                          [Lit (Word8 (n2w 120)),
                                                                                            App
                                                                                              (ast.Arith (ast.Shift Lsl)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W8))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v1")))],
                                                                                                Lit (Word8 (n2w 3))]]]],
                                                                                Lit (Word64 (n2w 3))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 12))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 32))],
                                                            App (ast.Arith ast.Or (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [App (FromTo (WordT W8) IntT)
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W8))
                                                                                              [Lit (Word8 (n2w 120)),
                                                                                                App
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
                                                                                                                "v2")))],
                                                                                                    Lit
                                                                                                      (Word8
                                                                                                        (n2w 3))]]]],
                                                                                    Lit (Word64 (n2w 3))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 16))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 261889925840896))]]]]]]],
                                    Lit (Word64 (n2w 32))]]],
                        Lit (Word8 (n2w 0))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 1095216660480)),
                                            App (ast.Arith ast.Or (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [App (FromTo (WordT W8) IntT)
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [Lit (Word8 (n2w 120)),
                                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word8 (n2w 3))]]]],
                                                                Lit (Word64 (n2w 3))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 56))],
                                                    Lit (Word64 (n2w 32))],
                                                App (ast.Arith ast.Or (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [App (FromTo (WordT W8) IntT)
                                                                              [App (ast.Arith ast.And (WordT W8))
                                                                                  [Lit (Word8 (n2w 8)),
                                                                                    App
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
                                                                                            Lit (Word8 (n2w 7))],
                                                                                        Lit (Word8 (n2w 3))]]]],
                                                                        Lit (Word64 (n2w 3))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 22))],
                                                            Lit (Word64 (n2w 56))],
                                                        Lit (Word64 (n2w 32))],
                                                    App (ast.Arith ast.Or (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [App (FromTo (WordT W8) IntT)
                                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                                      [Lit (Word8 (n2w 8)),
                                                                                        App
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
                                                                                                                "v2")))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
                                                                                                Lit (Word8 (n2w 7))],
                                                                                            Lit (Word8 (n2w 3))]]]],
                                                                            Lit (Word64 (n2w 3))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 7))],
                                                                Lit (Word64 (n2w 56))],
                                                            Lit (Word64 (n2w 32))],
                                                        App (ast.Arith ast.Or (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [App (FromTo (WordT W8) IntT)
                                                                                      [App
                                                                                          (ast.Arith ast.And (WordT W8))
                                                                                          [Lit (Word8 (n2w 8)),
                                                                                            App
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
                                                                                                                    "v3")))],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w 3))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 7))],
                                                                                                Lit (Word8 (n2w 3))]]]],
                                                                                Lit (Word64 (n2w 3))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 5))],
                                                                    Lit (Word64 (n2w 56))],
                                                                Lit (Word64 (n2w 32))],
                                                            App (ast.Arith ast.Or (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [App (FromTo (WordT W8) IntT)
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W8))
                                                                                              [Lit (Word8 (n2w 120)),
                                                                                                App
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
                                                                                                        (n2w 3))]]]],
                                                                                    Lit (Word64 (n2w 3))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 12))],
                                                                        Lit (Word64 (n2w 56))],
                                                                    Lit (Word64 (n2w 32))],
                                                                App (ast.Arith ast.Or (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl)
                                                                                    (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W64))
                                                                                      [App (FromTo IntT (WordT W64))
                                                                                          [App (FromTo (WordT W8) IntT)
                                                                                              [App
                                                                                                  (ast.Arith ast.And
                                                                                                    (WordT W8))
                                                                                                  [Lit
                                                                                                      (Word8 (n2w 120)),
                                                                                                    App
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
                                                                                                                    "v2")))],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w
                                                                                                              3))]]]],
                                                                                        Lit (Word64 (n2w 3))],
                                                                                    Lit (Word64 (n2w 32))],
                                                                                Lit (Word64 (n2w 16))],
                                                                            Lit (Word64 (n2w 56))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 1022202216448))]]]]]]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 1095216660480)),
                                                App (ast.Arith ast.Or (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [App (FromTo (WordT W8) IntT)
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [Lit (Word8 (n2w 120)),
                                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Lit (Word8 (n2w 3))]]]],
                                                            Lit (Word64 (n2w 3))],
                                                        Lit (Word64 (n2w 32))],
                                                    App (ast.Arith ast.Or (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (FromTo IntT (WordT W64))
                                                                      [App (FromTo (WordT W8) IntT)
                                                                          [App (ast.Arith ast.And (WordT W8))
                                                                              [Lit (Word8 (n2w 8)),
                                                                                App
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
                                                                                        Lit (Word8 (n2w 7))],
                                                                                    Lit (Word8 (n2w 3))]]]],
                                                                    Lit (Word64 (n2w 3))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 5))],
                                                        App (ast.Arith ast.Or (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [App (FromTo (WordT W8) IntT)
                                                                              [App (ast.Arith ast.And (WordT W8))
                                                                                  [Lit (Word8 (n2w 8)),
                                                                                    App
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
                                                                                            Lit (Word8 (n2w 7))],
                                                                                        Lit (Word8 (n2w 3))]]]],
                                                                        Lit (Word64 (n2w 3))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 22))],
                                                            App (ast.Arith ast.Or (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [App (FromTo (WordT W8) IntT)
                                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                                      [Lit (Word8 (n2w 120)),
                                                                                        App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v1")))],
                                                                                            Lit (Word8 (n2w 3))]]]],
                                                                            Lit (Word64 (n2w 3))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 12))],
                                                                Lit (Word64 (n2w 17200385796096393216))]]]]],
                                            Lit (Word64 (n2w 32))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 1095216660480)),
                                                    App (ast.Arith ast.Or (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [App (FromTo (WordT W8) IntT)
                                                                              [App (ast.Arith ast.And (WordT W8))
                                                                                  [Lit (Word8 (n2w 120)),
                                                                                    App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v1")))],
                                                                                        Lit (Word8 (n2w 3))]]]],
                                                                        Lit (Word64 (n2w 3))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 40))],
                                                            Lit (Word64 (n2w 32))],
                                                        App (ast.Arith ast.Or (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [App (FromTo (WordT W8) IntT)
                                                                                      [App
                                                                                          (ast.Arith ast.And (WordT W8))
                                                                                          [Lit (Word8 (n2w 8)),
                                                                                            App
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
                                                                                                    Lit
                                                                                                      (Word8 (n2w 7))],
                                                                                                Lit (Word8 (n2w 3))]]]],
                                                                                Lit (Word64 (n2w 3))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 5))],
                                                                    Lit (Word64 (n2w 40))],
                                                                Lit (Word64 (n2w 32))],
                                                            App (ast.Arith ast.Or (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [App (FromTo (WordT W8) IntT)
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W8))
                                                                                              [Lit (Word8 (n2w 8)),
                                                                                                App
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
                                                                                                            (n2w 7))],
                                                                                                    Lit
                                                                                                      (Word8
                                                                                                        (n2w 3))]]]],
                                                                                    Lit (Word64 (n2w 3))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 22))],
                                                                        Lit (Word64 (n2w 40))],
                                                                    Lit (Word64 (n2w 32))],
                                                                App (ast.Arith ast.Or (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl)
                                                                                    (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W64))
                                                                                      [App (FromTo IntT (WordT W64))
                                                                                          [App (FromTo (WordT W8) IntT)
                                                                                              [App
                                                                                                  (ast.Arith ast.And
                                                                                                    (WordT W8))
                                                                                                  [Lit
                                                                                                      (Word8 (n2w 120)),
                                                                                                    App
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
                                                                                                            (n2w
                                                                                                              3))]]]],
                                                                                        Lit (Word64 (n2w 3))],
                                                                                    Lit (Word64 (n2w 32))],
                                                                                Lit (Word64 (n2w 12))],
                                                                            Lit (Word64 (n2w 40))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 67189003794776064))]]]]],
                                                Lit (Word64 (n2w 32))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith ast.Or (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [App (FromTo (WordT W8) IntT)
                                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                                      [Lit (Word8 (n2w 120)),
                                                                                        App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v1")))],
                                                                                            Lit (Word8 (n2w 3))]]]],
                                                                            Lit (Word64 (n2w 3))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 32))],
                                                            App (ast.Arith ast.Or (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [App (FromTo (WordT W8) IntT)
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W8))
                                                                                              [Lit (Word8 (n2w 8)),
                                                                                                App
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
                                                                                                            (n2w 7))],
                                                                                                    Lit
                                                                                                      (Word8
                                                                                                        (n2w 3))]]]],
                                                                                    Lit (Word64 (n2w 3))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 5))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 32))],
                                                                App (ast.Arith ast.Or (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl)
                                                                                    (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W64))
                                                                                      [App (FromTo IntT (WordT W64))
                                                                                          [App (FromTo (WordT W8) IntT)
                                                                                              [App
                                                                                                  (ast.Arith ast.And
                                                                                                    (WordT W8))
                                                                                                  [Lit (Word8 (n2w 8)),
                                                                                                    App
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
                                                                                                                  7))],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w
                                                                                                              3))]]]],
                                                                                        Lit (Word64 (n2w 3))],
                                                                                    Lit (Word64 (n2w 32))],
                                                                                Lit (Word64 (n2w 22))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    App (ast.Arith ast.Or (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl)
                                                                                    (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsr)
                                                                                            (WordT W64))
                                                                                          [App (FromTo IntT (WordT W64))
                                                                                              [App
                                                                                                  (FromTo (WordT W8)
                                                                                                    IntT)
                                                                                                  [App
                                                                                                      (ast.Arith ast.And
                                                                                                        (WordT W8))
                                                                                                      [Lit
                                                                                                          (Word8
                                                                                                            (n2w 120)),
                                                                                                        App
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
                                                                                                                  3))]]]],
                                                                                            Lit (Word64 (n2w 3))],
                                                                                        Lit (Word64 (n2w 32))],
                                                                                    Lit (Word64 (n2w 12))],
                                                                                Lit (Word64 (n2w 48))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 262456861523968))]]]]],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 1095216660480)),
                                                            App (ast.Arith ast.Or (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [App (FromTo (WordT W8) IntT)
                                                                                      [App
                                                                                          (ast.Arith ast.And (WordT W8))
                                                                                          [Lit (Word8 (n2w 120)),
                                                                                            App
                                                                                              (ast.Arith (ast.Shift Lsl)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W8))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v1")))],
                                                                                                Lit (Word8 (n2w 3))]]]],
                                                                                Lit (Word64 (n2w 3))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 56))],
                                                                    Lit (Word64 (n2w 32))],
                                                                App (ast.Arith ast.Or (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl)
                                                                                    (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W64))
                                                                                      [App (FromTo IntT (WordT W64))
                                                                                          [App (FromTo (WordT W8) IntT)
                                                                                              [App
                                                                                                  (ast.Arith ast.And
                                                                                                    (WordT W8))
                                                                                                  [Lit (Word8 (n2w 8)),
                                                                                                    App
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
                                                                                                                  7))],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w
                                                                                                              3))]]]],
                                                                                        Lit (Word64 (n2w 3))],
                                                                                    Lit (Word64 (n2w 32))],
                                                                                Lit (Word64 (n2w 5))],
                                                                            Lit (Word64 (n2w 56))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    App (ast.Arith ast.Or (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl)
                                                                                    (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsr)
                                                                                            (WordT W64))
                                                                                          [App (FromTo IntT (WordT W64))
                                                                                              [App
                                                                                                  (FromTo (WordT W8)
                                                                                                    IntT)
                                                                                                  [App
                                                                                                      (ast.Arith ast.And
                                                                                                        (WordT W8))
                                                                                                      [Lit
                                                                                                          (Word8
                                                                                                            (n2w 8)),
                                                                                                        App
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
                                                                                                                      7))],
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  3))]]]],
                                                                                            Lit (Word64 (n2w 3))],
                                                                                        Lit (Word64 (n2w 32))],
                                                                                    Lit (Word64 (n2w 22))],
                                                                                Lit (Word64 (n2w 56))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        App (ast.Arith ast.Or (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W64))
                                                                                                  [App
                                                                                                      (FromTo (WordT W8)
                                                                                                        IntT)
                                                                                                      [App
                                                                                                          (ast.Arith
                                                                                                            ast.And
                                                                                                            (WordT W8))
                                                                                                          [Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  120)),
                                                                                                            App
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
                                                                                                                      3))]]]],
                                                                                                Lit (Word64 (n2w 3))],
                                                                                            Lit (Word64 (n2w 32))],
                                                                                        Lit (Word64 (n2w 12))],
                                                                                    Lit (Word64 (n2w 56))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 1022202216448))]]]]],
                                                        Lit (Word64 (n2w 32))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 16)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 250)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 241)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 238)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 63)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (Word8 (n2w 203)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (Word8 (n2w 77)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (Word8 (n2w 108)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (Word8 (n2w 0)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (Word8 (n2w 192)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (Word8 (n2w 224)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (Word8 (n2w 99)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsl)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W8))
                                                                                                  [App
                                                                                                      (FromTo
                                                                                                        (WordT W64)
                                                                                                        IntT)
                                                                                                      [App
                                                                                                          (ast.Arith
                                                                                                            (ast.Shift
                                                                                                              Lsr)
                                                                                                            (WordT W64))
                                                                                                          [App
                                                                                                              (ast.Arith
                                                                                                                ast.And
                                                                                                                (WordT
                                                                                                                  W64))
                                                                                                              [Lit
                                                                                                                  (Word64
                                                                                                                    (n2w
                                                                                                                      1095216660480)),
                                                                                                                App
                                                                                                                  (ast.Arith
                                                                                                                    ast.Or
                                                                                                                    (WordT
                                                                                                                      W64))
                                                                                                                  [App
                                                                                                                      (ast.Arith
                                                                                                                        (ast.Shift
                                                                                                                          Lsl)
                                                                                                                        (WordT
                                                                                                                          W64))
                                                                                                                      [App
                                                                                                                          (ast.Arith
                                                                                                                            (ast.Shift
                                                                                                                              Lsr)
                                                                                                                            (WordT
                                                                                                                              W64))
                                                                                                                          [App
                                                                                                                              (FromTo
                                                                                                                                IntT
                                                                                                                                (WordT
                                                                                                                                  W64))
                                                                                                                              [App
                                                                                                                                  (FromTo
                                                                                                                                    (WordT
                                                                                                                                      W8)
                                                                                                                                    IntT)
                                                                                                                                  [App
                                                                                                                                      (ast.Arith
                                                                                                                                        ast.And
                                                                                                                                        (WordT
                                                                                                                                          W8))
                                                                                                                                      [Lit
                                                                                                                                          (Word8
                                                                                                                                            (n2w
                                                                                                                                              120)),
                                                                                                                                        App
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
                                                                                                                                                  3))]]]],
                                                                                                                            Lit
                                                                                                                              (Word64
                                                                                                                                (n2w
                                                                                                                                  3))],
                                                                                                                        Lit
                                                                                                                          (Word64
                                                                                                                            (n2w
                                                                                                                              32))],
                                                                                                                    App
                                                                                                                      (ast.Arith
                                                                                                                        ast.Or
                                                                                                                        (WordT
                                                                                                                          W64))
                                                                                                                      [App
                                                                                                                          (ast.Arith
                                                                                                                            (ast.Shift
                                                                                                                              Lsl)
                                                                                                                            (WordT
                                                                                                                              W64))
                                                                                                                          [App
                                                                                                                              (ast.Arith
                                                                                                                                (ast.Shift
                                                                                                                                  Lsl)
                                                                                                                                (WordT
                                                                                                                                  W64))
                                                                                                                              [App
                                                                                                                                  (ast.Arith
                                                                                                                                    (ast.Shift
                                                                                                                                      Lsr)
                                                                                                                                    (WordT
                                                                                                                                      W64))
                                                                                                                                  [App
                                                                                                                                      (FromTo
                                                                                                                                        IntT
                                                                                                                                        (WordT
                                                                                                                                          W64))
                                                                                                                                      [App
                                                                                                                                          (FromTo
                                                                                                                                            (WordT
                                                                                                                                              W8)
                                                                                                                                            IntT)
                                                                                                                                          [App
                                                                                                                                              (ast.Arith
                                                                                                                                                ast.And
                                                                                                                                                (WordT
                                                                                                                                                  W8))
                                                                                                                                              [Lit
                                                                                                                                                  (Word8
                                                                                                                                                    (n2w
                                                                                                                                                      8)),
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
                                                                                                                                                              7))],
                                                                                                                                                    Lit
                                                                                                                                                      (Word8
                                                                                                                                                        (n2w
                                                                                                                                                          3))]]]],
                                                                                                                                    Lit
                                                                                                                                      (Word64
                                                                                                                                        (n2w
                                                                                                                                          3))],
                                                                                                                                Lit
                                                                                                                                  (Word64
                                                                                                                                    (n2w
                                                                                                                                      32))],
                                                                                                                            Lit
                                                                                                                              (Word64
                                                                                                                                (n2w
                                                                                                                                  5))],
                                                                                                                        Lit
                                                                                                                          (Word64
                                                                                                                            (n2w
                                                                                                                              7803835523906142208))]]],
                                                                                                            Lit
                                                                                                              (Word64
                                                                                                                (n2w
                                                                                                                  32))]]],
                                                                                                Lit (Word8 (n2w 0))],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsl)
                                                                                                    (WordT W8))
                                                                                                  [App
                                                                                                      (FromTo IntT
                                                                                                        (WordT W8))
                                                                                                      [App
                                                                                                          (FromTo
                                                                                                            (WordT W64)
                                                                                                            IntT)
                                                                                                          [App
                                                                                                              (ast.Arith
                                                                                                                (ast.Shift
                                                                                                                  Lsr)
                                                                                                                (WordT
                                                                                                                  W64))
                                                                                                              [App
                                                                                                                  (ast.Arith
                                                                                                                    ast.And
                                                                                                                    (WordT
                                                                                                                      W64))
                                                                                                                  [Lit
                                                                                                                      (Word64
                                                                                                                        (n2w
                                                                                                                          1095216660480)),
                                                                                                                    App
                                                                                                                      (ast.Arith
                                                                                                                        ast.Or
                                                                                                                        (WordT
                                                                                                                          W64))
                                                                                                                      [App
                                                                                                                          (ast.Arith
                                                                                                                            (ast.Shift
                                                                                                                              Lsl)
                                                                                                                            (WordT
                                                                                                                              W64))
                                                                                                                          [App
                                                                                                                              (ast.Arith
                                                                                                                                (ast.Shift
                                                                                                                                  Lsr)
                                                                                                                                (WordT
                                                                                                                                  W64))
                                                                                                                              [App
                                                                                                                                  (ast.Arith
                                                                                                                                    (ast.Shift
                                                                                                                                      Lsl)
                                                                                                                                    (WordT
                                                                                                                                      W64))
                                                                                                                                  [App
                                                                                                                                      (ast.Arith
                                                                                                                                        (ast.Shift
                                                                                                                                          Lsr)
                                                                                                                                        (WordT
                                                                                                                                          W64))
                                                                                                                                      [App
                                                                                                                                          (FromTo
                                                                                                                                            IntT
                                                                                                                                            (WordT
                                                                                                                                              W64))
                                                                                                                                          [App
                                                                                                                                              (FromTo
                                                                                                                                                (WordT
                                                                                                                                                  W8)
                                                                                                                                                IntT)
                                                                                                                                              [App
                                                                                                                                                  (ast.Arith
                                                                                                                                                    ast.And
                                                                                                                                                    (WordT
                                                                                                                                                      W8))
                                                                                                                                                  [Lit
                                                                                                                                                      (Word8
                                                                                                                                                        (n2w
                                                                                                                                                          120)),
                                                                                                                                                    App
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
                                                                                                                                                              3))]]]],
                                                                                                                                        Lit
                                                                                                                                          (Word64
                                                                                                                                            (n2w
                                                                                                                                              3))],
                                                                                                                                    Lit
                                                                                                                                      (Word64
                                                                                                                                        (n2w
                                                                                                                                          32))],
                                                                                                                                Lit
                                                                                                                                  (Word64
                                                                                                                                    (n2w
                                                                                                                                      40))],
                                                                                                                            Lit
                                                                                                                              (Word64
                                                                                                                                (n2w
                                                                                                                                  32))],
                                                                                                                        App
                                                                                                                          (ast.Arith
                                                                                                                            ast.Or
                                                                                                                            (WordT
                                                                                                                              W64))
                                                                                                                          [App
                                                                                                                              (ast.Arith
                                                                                                                                (ast.Shift
                                                                                                                                  Lsl)
                                                                                                                                (WordT
                                                                                                                                  W64))
                                                                                                                              [App
                                                                                                                                  (ast.Arith
                                                                                                                                    (ast.Shift
                                                                                                                                      Lsr)
                                                                                                                                    (WordT
                                                                                                                                      W64))
                                                                                                                                  [App
                                                                                                                                      (ast.Arith
                                                                                                                                        (ast.Shift
                                                                                                                                          Lsl)
                                                                                                                                        (WordT
                                                                                                                                          W64))
                                                                                                                                      [App
                                                                                                                                          (ast.Arith
                                                                                                                                            (ast.Shift
                                                                                                                                              Lsl)
                                                                                                                                            (WordT
                                                                                                                                              W64))
                                                                                                                                          [App
                                                                                                                                              (ast.Arith
                                                                                                                                                (ast.Shift
                                                                                                                                                  Lsr)
                                                                                                                                                (WordT
                                                                                                                                                  W64))
                                                                                                                                              [App
                                                                                                                                                  (FromTo
                                                                                                                                                    IntT
                                                                                                                                                    (WordT
                                                                                                                                                      W64))
                                                                                                                                                  [App
                                                                                                                                                      (FromTo
                                                                                                                                                        (WordT
                                                                                                                                                          W8)
                                                                                                                                                        IntT)
                                                                                                                                                      [App
                                                                                                                                                          (ast.Arith
                                                                                                                                                            ast.And
                                                                                                                                                            (WordT
                                                                                                                                                              W8))
                                                                                                                                                          [Lit
                                                                                                                                                              (Word8
                                                                                                                                                                (n2w
                                                                                                                                                                  8)),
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
                                                                                                                                                                          7))],
                                                                                                                                                                Lit
                                                                                                                                                                  (Word8
                                                                                                                                                                    (n2w
                                                                                                                                                                      3))]]]],
                                                                                                                                                Lit
                                                                                                                                                  (Word64
                                                                                                                                                    (n2w
                                                                                                                                                      3))],
                                                                                                                                            Lit
                                                                                                                                              (Word64
                                                                                                                                                (n2w
                                                                                                                                                  32))],
                                                                                                                                        Lit
                                                                                                                                          (Word64
                                                                                                                                            (n2w
                                                                                                                                              5))],
                                                                                                                                    Lit
                                                                                                                                      (Word64
                                                                                                                                        (n2w
                                                                                                                                          40))],
                                                                                                                                Lit
                                                                                                                                  (Word64
                                                                                                                                    (n2w
                                                                                                                                      32))],
                                                                                                                            Lit
                                                                                                                              (Word64
                                                                                                                                (n2w
                                                                                                                                  30483732246822912))]]],
                                                                                                                Lit
                                                                                                                  (Word64
                                                                                                                    (n2w
                                                                                                                      32))]]],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 0))],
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
                                                                                                          (FromTo IntT
                                                                                                            (WordT W8))
                                                                                                          [App
                                                                                                              (FromTo
                                                                                                                (WordT
                                                                                                                  W64)
                                                                                                                IntT)
                                                                                                              [App
                                                                                                                  (ast.Arith
                                                                                                                    (ast.Shift
                                                                                                                      Lsr)
                                                                                                                    (WordT
                                                                                                                      W64))
                                                                                                                  [App
                                                                                                                      (ast.Arith
                                                                                                                        ast.And
                                                                                                                        (WordT
                                                                                                                          W64))
                                                                                                                      [Lit
                                                                                                                          (Word64
                                                                                                                            (n2w
                                                                                                                              1095216660480)),
                                                                                                                        App
                                                                                                                          (ast.Arith
                                                                                                                            ast.Or
                                                                                                                            (WordT
                                                                                                                              W64))
                                                                                                                          [App
                                                                                                                              (ast.Arith
                                                                                                                                (ast.Shift
                                                                                                                                  Lsl)
                                                                                                                                (WordT
                                                                                                                                  W64))
                                                                                                                              [App
                                                                                                                                  (ast.Arith
                                                                                                                                    (ast.Shift
                                                                                                                                      Lsr)
                                                                                                                                    (WordT
                                                                                                                                      W64))
                                                                                                                                  [App
                                                                                                                                      (ast.Arith
                                                                                                                                        (ast.Shift
                                                                                                                                          Lsl)
                                                                                                                                        (WordT
                                                                                                                                          W64))
                                                                                                                                      [App
                                                                                                                                          (ast.Arith
                                                                                                                                            (ast.Shift
                                                                                                                                              Lsr)
                                                                                                                                            (WordT
                                                                                                                                              W64))
                                                                                                                                          [App
                                                                                                                                              (FromTo
                                                                                                                                                IntT
                                                                                                                                                (WordT
                                                                                                                                                  W64))
                                                                                                                                              [App
                                                                                                                                                  (FromTo
                                                                                                                                                    (WordT
                                                                                                                                                      W8)
                                                                                                                                                    IntT)
                                                                                                                                                  [App
                                                                                                                                                      (ast.Arith
                                                                                                                                                        ast.And
                                                                                                                                                        (WordT
                                                                                                                                                          W8))
                                                                                                                                                      [Lit
                                                                                                                                                          (Word8
                                                                                                                                                            (n2w
                                                                                                                                                              120)),
                                                                                                                                                        App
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
                                                                                                                                                                  3))]]]],
                                                                                                                                            Lit
                                                                                                                                              (Word64
                                                                                                                                                (n2w
                                                                                                                                                  3))],
                                                                                                                                        Lit
                                                                                                                                          (Word64
                                                                                                                                            (n2w
                                                                                                                                              32))],
                                                                                                                                    Lit
                                                                                                                                      (Word64
                                                                                                                                        (n2w
                                                                                                                                          48))],
                                                                                                                                Lit
                                                                                                                                  (Word64
                                                                                                                                    (n2w
                                                                                                                                      32))],
                                                                                                                            App
                                                                                                                              (ast.Arith
                                                                                                                                ast.Or
                                                                                                                                (WordT
                                                                                                                                  W64))
                                                                                                                              [App
                                                                                                                                  (ast.Arith
                                                                                                                                    (ast.Shift
                                                                                                                                      Lsl)
                                                                                                                                    (WordT
                                                                                                                                      W64))
                                                                                                                                  [App
                                                                                                                                      (ast.Arith
                                                                                                                                        (ast.Shift
                                                                                                                                          Lsr)
                                                                                                                                        (WordT
                                                                                                                                          W64))
                                                                                                                                      [App
                                                                                                                                          (ast.Arith
                                                                                                                                            (ast.Shift
                                                                                                                                              Lsl)
                                                                                                                                            (WordT
                                                                                                                                              W64))
                                                                                                                                          [App
                                                                                                                                              (ast.Arith
                                                                                                                                                (ast.Shift
                                                                                                                                                  Lsl)
                                                                                                                                                (WordT
                                                                                                                                                  W64))
                                                                                                                                              [App
                                                                                                                                                  (ast.Arith
                                                                                                                                                    (ast.Shift
                                                                                                                                                      Lsr)
                                                                                                                                                    (WordT
                                                                                                                                                      W64))
                                                                                                                                                  [App
                                                                                                                                                      (FromTo
                                                                                                                                                        IntT
                                                                                                                                                        (WordT
                                                                                                                                                          W64))
                                                                                                                                                      [App
                                                                                                                                                          (FromTo
                                                                                                                                                            (WordT
                                                                                                                                                              W8)
                                                                                                                                                            IntT)
                                                                                                                                                          [App
                                                                                                                                                              (ast.Arith
                                                                                                                                                                ast.And
                                                                                                                                                                (WordT
                                                                                                                                                                  W8))
                                                                                                                                                              [Lit
                                                                                                                                                                  (Word8
                                                                                                                                                                    (n2w
                                                                                                                                                                      8)),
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
                                                                                                                                                                              7))],
                                                                                                                                                                    Lit
                                                                                                                                                                      (Word8
                                                                                                                                                                        (n2w
                                                                                                                                                                          3))]]]],
                                                                                                                                                    Lit
                                                                                                                                                      (Word64
                                                                                                                                                        (n2w
                                                                                                                                                          3))],
                                                                                                                                                Lit
                                                                                                                                                  (Word64
                                                                                                                                                    (n2w
                                                                                                                                                      32))],
                                                                                                                                            Lit
                                                                                                                                              (Word64
                                                                                                                                                (n2w
                                                                                                                                                  5))],
                                                                                                                                        Lit
                                                                                                                                          (Word64
                                                                                                                                            (n2w
                                                                                                                                              48))],
                                                                                                                                    Lit
                                                                                                                                      (Word64
                                                                                                                                        (n2w
                                                                                                                                          32))],
                                                                                                                                Lit
                                                                                                                                  (Word64
                                                                                                                                    (n2w
                                                                                                                                      119073673314304))]]],
                                                                                                                    Lit
                                                                                                                      (Word64
                                                                                                                        (n2w
                                                                                                                          32))]]],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w 0))],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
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
                                                                                                              [App
                                                                                                                  (FromTo
                                                                                                                    (WordT
                                                                                                                      W64)
                                                                                                                    IntT)
                                                                                                                  [App
                                                                                                                      (ast.Arith
                                                                                                                        (ast.Shift
                                                                                                                          Lsr)
                                                                                                                        (WordT
                                                                                                                          W64))
                                                                                                                      [App
                                                                                                                          (ast.Arith
                                                                                                                            ast.And
                                                                                                                            (WordT
                                                                                                                              W64))
                                                                                                                          [Lit
                                                                                                                              (Word64
                                                                                                                                (n2w
                                                                                                                                  1095216660480)),
                                                                                                                            App
                                                                                                                              (ast.Arith
                                                                                                                                ast.Or
                                                                                                                                (WordT
                                                                                                                                  W64))
                                                                                                                              [App
                                                                                                                                  (ast.Arith
                                                                                                                                    (ast.Shift
                                                                                                                                      Lsl)
                                                                                                                                    (WordT
                                                                                                                                      W64))
                                                                                                                                  [App
                                                                                                                                      (ast.Arith
                                                                                                                                        (ast.Shift
                                                                                                                                          Lsr)
                                                                                                                                        (WordT
                                                                                                                                          W64))
                                                                                                                                      [App
                                                                                                                                          (ast.Arith
                                                                                                                                            (ast.Shift
                                                                                                                                              Lsl)
                                                                                                                                            (WordT
                                                                                                                                              W64))
                                                                                                                                          [App
                                                                                                                                              (ast.Arith
                                                                                                                                                (ast.Shift
                                                                                                                                                  Lsr)
                                                                                                                                                (WordT
                                                                                                                                                  W64))
                                                                                                                                              [App
                                                                                                                                                  (FromTo
                                                                                                                                                    IntT
                                                                                                                                                    (WordT
                                                                                                                                                      W64))
                                                                                                                                                  [App
                                                                                                                                                      (FromTo
                                                                                                                                                        (WordT
                                                                                                                                                          W8)
                                                                                                                                                        IntT)
                                                                                                                                                      [App
                                                                                                                                                          (ast.Arith
                                                                                                                                                            ast.And
                                                                                                                                                            (WordT
                                                                                                                                                              W8))
                                                                                                                                                          [Lit
                                                                                                                                                              (Word8
                                                                                                                                                                (n2w
                                                                                                                                                                  120)),
                                                                                                                                                            App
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
                                                                                                                                                                      3))]]]],
                                                                                                                                                Lit
                                                                                                                                                  (Word64
                                                                                                                                                    (n2w
                                                                                                                                                      3))],
                                                                                                                                            Lit
                                                                                                                                              (Word64
                                                                                                                                                (n2w
                                                                                                                                                  32))],
                                                                                                                                        Lit
                                                                                                                                          (Word64
                                                                                                                                            (n2w
                                                                                                                                              56))],
                                                                                                                                    Lit
                                                                                                                                      (Word64
                                                                                                                                        (n2w
                                                                                                                                          32))],
                                                                                                                                App
                                                                                                                                  (ast.Arith
                                                                                                                                    ast.Or
                                                                                                                                    (WordT
                                                                                                                                      W64))
                                                                                                                                  [App
                                                                                                                                      (ast.Arith
                                                                                                                                        (ast.Shift
                                                                                                                                          Lsl)
                                                                                                                                        (WordT
                                                                                                                                          W64))
                                                                                                                                      [App
                                                                                                                                          (ast.Arith
                                                                                                                                            (ast.Shift
                                                                                                                                              Lsr)
                                                                                                                                            (WordT
                                                                                                                                              W64))
                                                                                                                                          [App
                                                                                                                                              (ast.Arith
                                                                                                                                                (ast.Shift
                                                                                                                                                  Lsl)
                                                                                                                                                (WordT
                                                                                                                                                  W64))
                                                                                                                                              [App
                                                                                                                                                  (ast.Arith
                                                                                                                                                    (ast.Shift
                                                                                                                                                      Lsl)
                                                                                                                                                    (WordT
                                                                                                                                                      W64))
                                                                                                                                                  [App
                                                                                                                                                      (ast.Arith
                                                                                                                                                        (ast.Shift
                                                                                                                                                          Lsr)
                                                                                                                                                        (WordT
                                                                                                                                                          W64))
                                                                                                                                                      [App
                                                                                                                                                          (FromTo
                                                                                                                                                            IntT
                                                                                                                                                            (WordT
                                                                                                                                                              W64))
                                                                                                                                                          [App
                                                                                                                                                              (FromTo
                                                                                                                                                                (WordT
                                                                                                                                                                  W8)
                                                                                                                                                                IntT)
                                                                                                                                                              [App
                                                                                                                                                                  (ast.Arith
                                                                                                                                                                    ast.And
                                                                                                                                                                    (WordT
                                                                                                                                                                      W8))
                                                                                                                                                                  [Lit
                                                                                                                                                                      (Word8
                                                                                                                                                                        (n2w
                                                                                                                                                                          8)),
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
                                                                                                                                                                                  7))],
                                                                                                                                                                        Lit
                                                                                                                                                                          (Word8
                                                                                                                                                                            (n2w
                                                                                                                                                                              3))]]]],
                                                                                                                                                        Lit
                                                                                                                                                          (Word64
                                                                                                                                                            (n2w
                                                                                                                                                              3))],
                                                                                                                                                    Lit
                                                                                                                                                      (Word64
                                                                                                                                                        (n2w
                                                                                                                                                          32))],
                                                                                                                                                Lit
                                                                                                                                                  (Word64
                                                                                                                                                    (n2w
                                                                                                                                                      5))],
                                                                                                                                            Lit
                                                                                                                                              (Word64
                                                                                                                                                (n2w
                                                                                                                                                  56))],
                                                                                                                                        Lit
                                                                                                                                          (Word64
                                                                                                                                            (n2w
                                                                                                                                              32))],
                                                                                                                                    Lit
                                                                                                                                      (Word64
                                                                                                                                        (n2w
                                                                                                                                          463856467968))]]],
                                                                                                                        Lit
                                                                                                                          (Word64
                                                                                                                            (n2w
                                                                                                                              32))]]],
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  0))],
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  63)),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Lit
                                                                                                                  (Word8
                                                                                                                    (n2w
                                                                                                                      203)),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Lit
                                                                                                                      (Word8
                                                                                                                        (n2w
                                                                                                                          93)),
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "::"))))
                                                                                                                      [Lit
                                                                                                                          (Word8
                                                                                                                            (n2w
                                                                                                                              108)),
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "[]"))))
                                                                                                                          []]]]]]]]]]]]]]]]]]]]]]]]]]]]])))

/- HOL4: arm7Prog_env_66 = write «arm7_enc_fpsub» arm7_enc_fpsub_v arm7Prog_env_65 -/
def arm7Prog_env_66 : sem_env v := write (implode (lit "arm7_enc_fpsub")) arm7_enc_fpsub_v arm7Prog_env_65

end arm7Prog
