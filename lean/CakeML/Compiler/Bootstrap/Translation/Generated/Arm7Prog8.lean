import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog7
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

/- HOL4: arm7_enc_fpfma_v =
  Closure (merge_env arm7Prog_env_73 (merge_env ag32Prog_env_72 init_env)) «v1»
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
                                               Lit (Word64 0xEEA00B0000000000w)]]]]]]]; Lit (Word64 32w)]]];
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
                                                  Lit (Word64 0xEEA00B00000000w)]]]]]]]; Lit (Word64 32w)]]];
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
                                                     Lit (Word64 0xEEA000000000w)]]]]]]]; Lit (Word64 32w)]]];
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
def arm7_enc_fpfma_v : v :=
  Closure (merge_env arm7Prog_env_73 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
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
                                                        Lit (Word64 (n2w 17194755471928459264))]]]]]]],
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
                                                            Lit (Word64 (n2w 67167013562220544))]]]]]]],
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
                                                                Lit (Word64 (n2w 262370962178048))]]]]]]],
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

/- HOL4: arm7Prog_env_74 = write «arm7_enc_fpfma» arm7_enc_fpfma_v arm7Prog_env_73 -/
def arm7Prog_env_74 : sem_env v := write (implode (lit "arm7_enc_fpfma")) arm7_enc_fpfma_v arm7Prog_env_73

/- HOL4: arm7_enc_v =
  Closure (merge_env arm7Prog_env_74 (merge_env ag32Prog_env_72 init_env)) «v108»
    (Mat (Var (Short «v108»))
       [(Pcon (SOME (Short «Inst»)) [Pvar «v96»],
         Mat (Var (Short «v96»))
           [(Pcon (SOME (Short «Skip»)) [],Var (Short «arm7_enc_skip»));
            (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
             App Opapp [App Opapp [Var (Short «arm7_enc_const»); Var (Short «v2»)]; Var (Short «v1»)]);
            (Pcon (SOME (Short «Arith»)) [Pvar «v47»],
             Mat (Var (Short «v47»))
               [(Pcon (SOME (Short «Binop»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
                 Mat (Var (Short «v5»))
                   [(Pcon (SOME (Short «Reg_1»)) [Pvar «v3»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «Add»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_add_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «Sub»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_sub_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «And»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_and_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «Or»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_or_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «Xor»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_xor_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)])]);
                    (Pcon (SOME (Short «Imm_1»)) [Pvar «v4»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «Add»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_add_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «Sub»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_sub_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «And»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_and_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «Or»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_or_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «Xor»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_xor_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)])])]);
                (Pcon (SOME (Short «Shift_1»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «Reg_1»)) [Pvar «v9»],
                     Mat (Var (Short «v14»))
                       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_lsl_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_lsr_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_asr_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_ror_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)])]);
                    (Pcon (SOME (Short «Imm_1»)) [Pvar «v10»],
                     Mat (Var (Short «v14»))
                       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_lsl_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_lsr_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_asr_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm7_enc_arith_ror_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)])])]);
                (Pcon (SOME (Short «Div_1»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
                (Pcon (SOME (Short «Longmul»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «arm7_enc_arith_longmul»); Var (Short «v21»)]; Var (Short «v20»)];
                       Var (Short «v19»)]; Var (Short «v18»)]);
                (Pcon (SOME (Short «Longdiv»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
                (Pcon (SOME (Short «Addcarry»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «arm7_enc_arith_addcarry»); Var (Short «v30»)]; Var (Short «v29»)];
                       Var (Short «v28»)]; Var (Short «v27»)]);
                (Pcon (SOME (Short «Addoverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «arm7_enc_arith_addoverflow»); Var (Short «v34»)]; Var (Short «v33»)];
                       Var (Short «v32»)]; Var (Short «v31»)]);
                (Pcon (SOME (Short «Suboverflow»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «arm7_enc_arith_suboverflow»); Var (Short «v38»)]; Var (Short «v37»)];
                       Var (Short «v36»)]; Var (Short «v35»)]);
                (Pcon (SOME (Short «Imul»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                 App Opapp
                   [App Opapp
                      [App Opapp [App Opapp [Var (Short «arm7_enc_arith_imul»); Var (Short «v42»)]; Var (Short «v41»)];
                       Var (Short «v40»)]; Var (Short «v39»)]);
                (Pcon (SOME (Short «Idiv»)) [Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»],
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]);
            (Pcon (SOME (Short «Mem»)) [Pvar «v52»; Pvar «v51»; Pvar «v50»],
             Mat (Var (Short «v50»))
               [(Pcon (SOME (Short «Addr»)) [Pvar «v49»; Pvar «v48»],
                 Mat (Var (Short «v52»))
                   [(Pcon (SOME (Short «Load»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm7_enc_mem_load»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Load8»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm7_enc_mem_load8»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Load16»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm7_enc_mem_load16»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Load32»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm7_enc_mem_load»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm7_enc_mem_store»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store8»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm7_enc_mem_store8»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store16»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm7_enc_mem_store16»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store32»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm7_enc_mem_store»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)])])]);
            (Pcon (SOME (Short «Fp»)) [Pvar «v95»],
             Mat (Var (Short «v95»))
               [(Pcon (SOME (Short «Fpless»)) [Pvar «v55»; Pvar «v54»; Pvar «v53»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm7_enc_fpless»); Var (Short «v55»)]; Var (Short «v54»)];
                    Var (Short «v53»)]);
                (Pcon (SOME (Short «Fplessequal»)) [Pvar «v58»; Pvar «v57»; Pvar «v56»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm7_enc_fplessequal»); Var (Short «v58»)]; Var (Short «v57»)];
                    Var (Short «v56»)]);
                (Pcon (SOME (Short «Fpequal»)) [Pvar «v61»; Pvar «v60»; Pvar «v59»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm7_enc_fpequal»); Var (Short «v61»)]; Var (Short «v60»)];
                    Var (Short «v59»)]);
                (Pcon (SOME (Short «Fpabs»)) [Pvar «v63»; Pvar «v62»],
                 App Opapp [App Opapp [Var (Short «arm7_enc_fpabs»); Var (Short «v63»)]; Var (Short «v62»)]);
                (Pcon (SOME (Short «Fpneg»)) [Pvar «v65»; Pvar «v64»],
                 App Opapp [App Opapp [Var (Short «arm7_enc_fpneg»); Var (Short «v65»)]; Var (Short «v64»)]);
                (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v67»; Pvar «v66»],
                 App Opapp [App Opapp [Var (Short «arm7_enc_fpsqrt»); Var (Short «v67»)]; Var (Short «v66»)]);
                (Pcon (SOME (Short «Fpadd»)) [Pvar «v70»; Pvar «v69»; Pvar «v68»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm7_enc_fpadd»); Var (Short «v70»)]; Var (Short «v69»)];
                    Var (Short «v68»)]);
                (Pcon (SOME (Short «Fpsub»)) [Pvar «v73»; Pvar «v72»; Pvar «v71»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm7_enc_fpsub»); Var (Short «v73»)]; Var (Short «v72»)];
                    Var (Short «v71»)]);
                (Pcon (SOME (Short «Fpmul»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm7_enc_fpmul»); Var (Short «v76»)]; Var (Short «v75»)];
                    Var (Short «v74»)]);
                (Pcon (SOME (Short «Fpdiv»)) [Pvar «v79»; Pvar «v78»; Pvar «v77»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm7_enc_fpdiv»); Var (Short «v79»)]; Var (Short «v78»)];
                    Var (Short «v77»)]);
                (Pcon (SOME (Short «Fpfma»)) [Pvar «v82»; Pvar «v81»; Pvar «v80»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm7_enc_fpfma»); Var (Short «v82»)]; Var (Short «v81»)];
                    Var (Short «v80»)]);
                (Pcon (SOME (Short «Fpmov»)) [Pvar «v84»; Pvar «v83»],
                 App Opapp [App Opapp [Var (Short «arm7_enc_fpmov»); Var (Short «v84»)]; Var (Short «v83»)]);
                (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v87»; Pvar «v86»; Pvar «v85»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm7_enc_fpmovtoreg»); Var (Short «v87»)]; Var (Short «v86»)];
                    Var (Short «v85»)]);
                (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v90»; Pvar «v89»; Pvar «v88»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm7_enc_fpmovfromreg»); Var (Short «v90»)]; Var (Short «v89»)];
                    Var (Short «v88»)]);
                (Pcon (SOME (Short «Fptoint»)) [Pvar «v92»; Pvar «v91»],
                 App Opapp [App Opapp [Var (Short «arm7_enc_fptoint»); Var (Short «v92»)]; Var (Short «v91»)]);
                (Pcon (SOME (Short «Fpfromint»)) [Pvar «v94»; Pvar «v93»],
                 App Opapp [App Opapp [Var (Short «arm7_enc_fpfromint»); Var (Short «v94»)]; Var (Short «v93»)])])]);
        (Pcon (SOME (Short «Jump_1»)) [Pvar «v97»],App Opapp [Var (Short «arm7_enc_jump»); Var (Short «v97»)]);
        (Pcon (SOME (Short «Jumpcmp»)) [Pvar «v103»; Pvar «v102»; Pvar «v101»; Pvar «v100»],
         Mat (Var (Short «v101»))
           [(Pcon (SOME (Short «Reg_1»)) [Pvar «v98»],
             Mat (Var (Short «v103»))
               [(Pcon (SOME (Short «Equal_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_equal_reg»); Var (Short «v102»)]; Var (Short «v98»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Lower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_lower_reg»); Var (Short «v102»)]; Var (Short «v98»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Less_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_less_reg»); Var (Short «v102»)]; Var (Short «v98»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Test»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_test_reg»); Var (Short «v102»)]; Var (Short «v98»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Notequal»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_notequal_reg»); Var (Short «v102»)]; Var (Short «v98»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Notlower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_notlower_reg»); Var (Short «v102»)]; Var (Short «v98»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Notless»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_notless_reg»); Var (Short «v102»)]; Var (Short «v98»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Nottest»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_nottest_reg»); Var (Short «v102»)]; Var (Short «v98»)];
                    Var (Short «v100»)])]);
            (Pcon (SOME (Short «Imm_1»)) [Pvar «v99»],
             Mat (Var (Short «v103»))
               [(Pcon (SOME (Short «Equal_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_equal_imm»); Var (Short «v102»)]; Var (Short «v99»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Lower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_lower_imm»); Var (Short «v102»)]; Var (Short «v99»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Less_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_less_imm»); Var (Short «v102»)]; Var (Short «v99»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Test»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_test_imm»); Var (Short «v102»)]; Var (Short «v99»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Notequal»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_notequal_imm»); Var (Short «v102»)]; Var (Short «v99»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Notlower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_notlower_imm»); Var (Short «v102»)]; Var (Short «v99»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Notless»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_notless_imm»); Var (Short «v102»)]; Var (Short «v99»)];
                    Var (Short «v100»)]);
                (Pcon (SOME (Short «Nottest»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm7_enc_jumpcmp_nottest_imm»); Var (Short «v102»)]; Var (Short «v99»)];
                    Var (Short «v100»)])])]);
        (Pcon (SOME (Short «Call»)) [Pvar «v104»],App Opapp [Var (Short «arm7_enc_call»); Var (Short «v104»)]);
        (Pcon (SOME (Short «Jumpreg»)) [Pvar «v105»],App Opapp [Var (Short «arm7_enc_jumpreg»); Var (Short «v105»)]);
        (Pcon (SOME (Short «Loc»)) [Pvar «v107»; Pvar «v106»],
         App Opapp [App Opapp [Var (Short «arm7_enc_loc»); Var (Short «v107»)]; Var (Short «v106»)])]) -/
def arm7_enc_v : v :=
  Closure (merge_env arm7Prog_env_74 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v108"))
    (Mat (Ident («namespace».Short (implode (lit "v108"))))
      [(Pcon (some («namespace».Short (implode (lit "Inst")))) [Pvar (implode (lit "v96"))],
          Mat (Ident («namespace».Short (implode (lit "v96"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
                Ident («namespace».Short (implode (lit "arm7_enc_skip")))),
              (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "arm7_enc_const"))),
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
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_add_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_sub_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_and_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_or_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_xor_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))])]),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v4"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_add_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_sub_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_and_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_or_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_xor_imm"))),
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
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_lsl_reg"))),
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
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_lsr_reg"))),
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
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_asr_reg"))),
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
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_ror_reg"))),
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
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_lsl_imm"))),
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
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_lsr_imm"))),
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
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_asr_imm"))),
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
                                            [Ident («namespace».Short (implode (lit "arm7_enc_arith_ror_imm"))),
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v10")))])])]),
                    (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                        [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                          Pvar (implode (lit "v18"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "arm7_enc_arith_longmul"))),
                                      Ident («namespace».Short (implode (lit "v21")))],
                                  Ident («namespace».Short (implode (lit "v20")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v18")))]),
                    (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                        [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                          Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                        [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                          Pvar (implode (lit "v27"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "arm7_enc_arith_addcarry"))),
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
                                    [Ident («namespace».Short (implode (lit "arm7_enc_arith_addoverflow"))),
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
                                    [Ident («namespace».Short (implode (lit "arm7_enc_arith_suboverflow"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v37")))],
                              Ident («namespace».Short (implode (lit "v36")))],
                          Ident («namespace».Short (implode (lit "v35")))]),
                    (Pcon (some («namespace».Short (implode (lit "Imul"))))
                        [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                          Pvar (implode (lit "v39"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "arm7_enc_arith_imul"))),
                                      Ident («namespace».Short (implode (lit "v42")))],
                                  Ident («namespace».Short (implode (lit "v41")))],
                              Ident («namespace».Short (implode (lit "v40")))],
                          Ident («namespace».Short (implode (lit "v39")))]),
                    (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                        [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44")),
                          Pvar (implode (lit "v43"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]),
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
                                      [Ident («namespace».Short (implode (lit "arm7_enc_mem_load"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm7_enc_mem_load8"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm7_enc_mem_load16"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm7_enc_mem_load"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm7_enc_mem_store"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm7_enc_mem_store8"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm7_enc_mem_store16"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm7_enc_mem_store"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))])])]),
              (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v95"))],
                Mat (Ident («namespace».Short (implode (lit "v95"))))
                  [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                        [Pvar (implode (lit "v55")), Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_fpless"))),
                                  Ident («namespace».Short (implode (lit "v55")))],
                              Ident («namespace».Short (implode (lit "v54")))],
                          Ident («namespace».Short (implode (lit "v53")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                        [Pvar (implode (lit "v58")), Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_fplessequal"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v56")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                        [Pvar (implode (lit "v61")), Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_fpequal"))),
                                  Ident («namespace».Short (implode (lit "v61")))],
                              Ident («namespace».Short (implode (lit "v60")))],
                          Ident («namespace».Short (implode (lit "v59")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                        [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "arm7_enc_fpabs"))),
                              Ident («namespace».Short (implode (lit "v63")))],
                          Ident («namespace».Short (implode (lit "v62")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                        [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "arm7_enc_fpneg"))),
                              Ident («namespace».Short (implode (lit "v65")))],
                          Ident («namespace».Short (implode (lit "v64")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                        [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "arm7_enc_fpsqrt"))),
                              Ident («namespace».Short (implode (lit "v67")))],
                          Ident («namespace».Short (implode (lit "v66")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                        [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_fpadd"))),
                                  Ident («namespace».Short (implode (lit "v70")))],
                              Ident («namespace».Short (implode (lit "v69")))],
                          Ident («namespace».Short (implode (lit "v68")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                        [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_fpsub"))),
                                  Ident («namespace».Short (implode (lit "v73")))],
                              Ident («namespace».Short (implode (lit "v72")))],
                          Ident («namespace».Short (implode (lit "v71")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                        [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_fpmul"))),
                                  Ident («namespace».Short (implode (lit "v76")))],
                              Ident («namespace».Short (implode (lit "v75")))],
                          Ident («namespace».Short (implode (lit "v74")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                        [Pvar (implode (lit "v79")), Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_fpdiv"))),
                                  Ident («namespace».Short (implode (lit "v79")))],
                              Ident («namespace».Short (implode (lit "v78")))],
                          Ident («namespace».Short (implode (lit "v77")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                        [Pvar (implode (lit "v82")), Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_fpfma"))),
                                  Ident («namespace».Short (implode (lit "v82")))],
                              Ident («namespace».Short (implode (lit "v81")))],
                          Ident («namespace».Short (implode (lit "v80")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                        [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "arm7_enc_fpmov"))),
                              Ident («namespace».Short (implode (lit "v84")))],
                          Ident («namespace».Short (implode (lit "v83")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                        [Pvar (implode (lit "v87")), Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_fpmovtoreg"))),
                                  Ident («namespace».Short (implode (lit "v87")))],
                              Ident («namespace».Short (implode (lit "v86")))],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                        [Pvar (implode (lit "v90")), Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_fpmovfromreg"))),
                                  Ident («namespace».Short (implode (lit "v90")))],
                              Ident («namespace».Short (implode (lit "v89")))],
                          Ident («namespace».Short (implode (lit "v88")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                        [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "arm7_enc_fptoint"))),
                              Ident («namespace».Short (implode (lit "v92")))],
                          Ident («namespace».Short (implode (lit "v91")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                        [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "arm7_enc_fpfromint"))),
                              Ident («namespace».Short (implode (lit "v94")))],
                          Ident («namespace».Short (implode (lit "v93")))])])]),
        (Pcon (some («namespace».Short (implode (lit "Jump_1")))) [Pvar (implode (lit "v97"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "arm7_enc_jump"))),
              Ident («namespace».Short (implode (lit "v97")))]),
        (Pcon (some («namespace».Short (implode (lit "Jumpcmp"))))
            [Pvar (implode (lit "v103")), Pvar (implode (lit "v102")), Pvar (implode (lit "v101")),
              Pvar (implode (lit "v100"))],
          Mat (Ident («namespace».Short (implode (lit "v101"))))
            [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v98"))],
                Mat (Ident («namespace».Short (implode (lit "v103"))))
                  [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_equal_reg"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v98")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_lower_reg"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v98")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_less_reg"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v98")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Test")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_test_reg"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v98")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_notequal_reg"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v98")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_notlower_reg"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v98")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_notless_reg"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v98")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_nottest_reg"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v98")))],
                          Ident («namespace».Short (implode (lit "v100")))])]),
              (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v99"))],
                Mat (Ident («namespace».Short (implode (lit "v103"))))
                  [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_equal_imm"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v99")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_lower_imm"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v99")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_less_imm"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v99")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Test")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_test_imm"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v99")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_notequal_imm"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v99")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_notlower_imm"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v99")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_notless_imm"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v99")))],
                          Ident («namespace».Short (implode (lit "v100")))]),
                    (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm7_enc_jumpcmp_nottest_imm"))),
                                  Ident («namespace».Short (implode (lit "v102")))],
                              Ident («namespace».Short (implode (lit "v99")))],
                          Ident («namespace».Short (implode (lit "v100")))])])]),
        (Pcon (some («namespace».Short (implode (lit "Call")))) [Pvar (implode (lit "v104"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "arm7_enc_call"))),
              Ident («namespace».Short (implode (lit "v104")))]),
        (Pcon (some («namespace».Short (implode (lit "Jumpreg")))) [Pvar (implode (lit "v105"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "arm7_enc_jumpreg"))),
              Ident («namespace».Short (implode (lit "v105")))]),
        (Pcon (some («namespace».Short (implode (lit "Loc"))))
            [Pvar (implode (lit "v107")), Pvar (implode (lit "v106"))],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "arm7_enc_loc"))),
                  Ident («namespace».Short (implode (lit "v107")))],
              Ident («namespace».Short (implode (lit "v106")))])])

/- HOL4: arm7Prog_env_75 = write «arm7_enc» arm7_enc_v arm7Prog_env_74 -/
def arm7Prog_env_75 : sem_env v := write (implode (lit "arm7_enc")) arm7_enc_v arm7Prog_env_74

/- HOL4: valid_immediate_v =
  Closure (merge_env arm7Prog_env_75 (merge_env ag32Prog_env_72 init_env)) «v1_x_»
    (App Opapp
       [App Opapp [App Opapp [Var (Short «o»); Var (Long «Option» (Short «isSome»))]; Var (Short «encodearmimmediate»)];
        Var (Short «v1_x_»)]) -/
def valid_immediate_v : v :=
  Closure (merge_env arm7Prog_env_75 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "isSome"))))],
            Ident («namespace».Short (implode (lit "encodearmimmediate")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: arm7Prog_env_76 = write «valid_immediate» valid_immediate_v arm7Prog_env_75 -/
def arm7Prog_env_76 : sem_env v := write (implode (lit "valid_immediate")) valid_immediate_v arm7Prog_env_75

/- HOL4: arm7_valid_imm_v =
  Closure (merge_env arm7Prog_env_76 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [Var (Short «valid_immediate»);
           App (Arith (Shift Lsl) (WordT W64)) [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)]])) -/
def arm7_valid_imm_v : v :=
  Closure (merge_env arm7Prog_env_76 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [Ident («namespace».Short (implode (lit "valid_immediate"))),
          App (ast.Arith (ast.Shift Lsl) (WordT W64))
            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))], Lit (Word64 (n2w 32))]]))

/- HOL4: arm7Prog_env_77 = write «arm7_valid_imm» arm7_valid_imm_v arm7Prog_env_76 -/
def arm7Prog_env_77 : sem_env v := write (implode (lit "arm7_valid_imm")) arm7_valid_imm_v arm7Prog_env_76

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def arm7_config_v : v := (HOL.Aux.specPick fun x => ASM_ASM_CONFIG_TYPE arm7_config x ∧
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
          (merge_env arm7Prog_env_77 (merge_env ag32Prog_env_72 init_env))
          (Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Con (some («namespace».Short (implode (lit "Armv7")))) [],
              Ident («namespace».Short (implode (lit "arm7_enc"))),
              App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
              Lit (IntLit (int_of_num 2)),
              Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 14))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (IntLit (int_of_num 13)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (IntLit (int_of_num 15)), Con (some («namespace».Short (implode (lit "[]")))) []]],
              Lit (IntLit (int_of_num 16)), Lit (IntLit (int_of_num 31)),
              App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
              Ident («namespace».Short (implode (lit "arm7_valid_imm"))),
              Con none [Lit (IntLit (-int_of_num 4095)), Lit (IntLit (int_of_num 4095))],
              Con none [Lit (IntLit (-int_of_num 255)), Lit (IntLit (int_of_num 255))],
              Con none [Lit (IntLit (-int_of_num 4095)), Lit (IntLit (int_of_num 4095))],
              Con none [Lit (IntLit (-int_of_num 33554424)), Lit (IntLit (int_of_num 33554439))],
              Con none [Lit (IntLit (-int_of_num 33554420)), Lit (IntLit (int_of_num 33554443))],
              Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147483647))]])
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
              [Con (some («namespace».Short (implode (lit "Armv7")))) [],
                Ident («namespace».Short (implode (lit "arm7_enc"))),
                App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Lit (IntLit (int_of_num 2)),
                Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 14))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (IntLit (int_of_num 13)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (IntLit (int_of_num 15)), Con (some («namespace».Short (implode (lit "[]")))) []]],
                Lit (IntLit (int_of_num 16)), Lit (IntLit (int_of_num 31)),
                App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Ident («namespace».Short (implode (lit "arm7_valid_imm"))),
                Con none [Lit (IntLit (-int_of_num 4095)), Lit (IntLit (int_of_num 4095))],
                Con none [Lit (IntLit (-int_of_num 255)), Lit (IntLit (int_of_num 255))],
                Con none [Lit (IntLit (-int_of_num 4095)), Lit (IntLit (int_of_num 4095))],
                Con none [Lit (IntLit (-int_of_num 33554424)), Lit (IntLit (int_of_num 33554439))],
                Con none [Lit (IntLit (-int_of_num 33554420)), Lit (IntLit (int_of_num 33554443))],
                Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147483647))]]) →
          refs' = [])).val

/- HOL4: arm7Prog_env_78 = write «arm7_config» arm7_config_v arm7Prog_env_77 -/
def arm7Prog_env_78 : sem_env v := write (implode (lit "arm7_config")) arm7_config_v arm7Prog_env_77

/- HOL4: arm7Prog_env_79 = write_mod «arm7Prog» arm7Prog_env_78 ag32Prog_env_72 -/
def arm7Prog_env_79 : sem_env v := write_mod (implode (lit "arm7Prog")) arm7Prog_env_78 ag32Prog_env_72

/- HOL4: ∀a b c. arm7_enc_Mem_Store a b c = arm7_enc (Inst (Mem Store a (Addr b c))) -/
def arm7_enc_Mem_Store (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (Mem Store a (Addr b c)))

/- HOL4: ∀a b c. arm7_enc_Mem_Store8 a b c = arm7_enc (Inst (Mem Store8 a (Addr b c))) -/
def arm7_enc_Mem_Store8 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (Mem Store8 a (Addr b c)))

/- HOL4: ∀a b c. arm7_enc_Mem_Store32 a b c = arm7_enc (Inst (Mem Store32 a (Addr b c))) -/
def arm7_enc_Mem_Store32 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (Mem Store32 a (Addr b c)))

/- HOL4: ∀a b c. arm7_enc_Mem_Store16 a b c = arm7_enc (Inst (Mem Store16 a (Addr b c))) -/
def arm7_enc_Mem_Store16 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (Mem Store16 a (Addr b c)))

/- HOL4: ∀a b c. arm7_enc_Mem_Load a b c = arm7_enc (Inst (Mem Load a (Addr b c))) -/
def arm7_enc_Mem_Load (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (Mem Load a (Addr b c)))

/- HOL4: ∀a b c. arm7_enc_Mem_Load8 a b c = arm7_enc (Inst (Mem Load8 a (Addr b c))) -/
def arm7_enc_Mem_Load8 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (Mem Load8 a (Addr b c)))

/- HOL4: ∀a b c. arm7_enc_Mem_Load32 a b c = arm7_enc (Inst (Mem Load32 a (Addr b c))) -/
def arm7_enc_Mem_Load32 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (Mem Load32 a (Addr b c)))

/- HOL4: ∀a b c. arm7_enc_Mem_Load16 a b c = arm7_enc (Inst (Mem Load16 a (Addr b c))) -/
def arm7_enc_Mem_Load16 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (Mem Load16 a (Addr b c)))

/- HOL4: ∀n c. arm7_enc_Loc n c = arm7_enc (Loc n c) -/
def arm7_enc_Loc (n : Nat) (c : Int) : List (word (Fin 8)) := arm7_enc (Loc n c)

/- HOL4: ∀c. arm7_enc_JumpReg c = arm7_enc (JumpReg c) -/
def arm7_enc_JumpReg (c : Nat) : List (word (Fin 8)) := arm7_enc (JumpReg c)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_Test_Reg n c c0 = arm7_enc (JumpCmp Test n (Reg c) c0) -/
def arm7_enc_JumpCmp_Test_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp asm.Test n (Reg c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_Test_Imm n c c0 = arm7_enc (JumpCmp Test n (Imm c) c0) -/
def arm7_enc_JumpCmp_Test_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp asm.Test n (Imm c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_NotTest_Reg n c c0 = arm7_enc (JumpCmp NotTest n (Reg c) c0) -/
def arm7_enc_JumpCmp_NotTest_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp NotTest n (Reg c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_NotTest_Imm n c c0 = arm7_enc (JumpCmp NotTest n (Imm c) c0) -/
def arm7_enc_JumpCmp_NotTest_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp NotTest n (Imm c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_NotLower_Reg n c c0 = arm7_enc (JumpCmp NotLower n (Reg c) c0) -/
def arm7_enc_JumpCmp_NotLower_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp NotLower n (Reg c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_NotLower_Imm n c c0 = arm7_enc (JumpCmp NotLower n (Imm c) c0) -/
def arm7_enc_JumpCmp_NotLower_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp NotLower n (Imm c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_NotLess_Reg n c c0 = arm7_enc (JumpCmp NotLess n (Reg c) c0) -/
def arm7_enc_JumpCmp_NotLess_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp NotLess n (Reg c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_NotLess_Imm n c c0 = arm7_enc (JumpCmp NotLess n (Imm c) c0) -/
def arm7_enc_JumpCmp_NotLess_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp NotLess n (Imm c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_NotEqual_Reg n c c0 = arm7_enc (JumpCmp NotEqual n (Reg c) c0) -/
def arm7_enc_JumpCmp_NotEqual_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp NotEqual n (Reg c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_NotEqual_Imm n c c0 = arm7_enc (JumpCmp NotEqual n (Imm c) c0) -/
def arm7_enc_JumpCmp_NotEqual_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp NotEqual n (Imm c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_Lower_Reg n c c0 = arm7_enc (JumpCmp Lower n (Reg c) c0) -/
def arm7_enc_JumpCmp_Lower_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp Lower n (Reg c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_Lower_Imm n c c0 = arm7_enc (JumpCmp Lower n (Imm c) c0) -/
def arm7_enc_JumpCmp_Lower_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp Lower n (Imm c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_Less_Reg n c c0 = arm7_enc (JumpCmp Less n (Reg c) c0) -/
def arm7_enc_JumpCmp_Less_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp asm.Less n (Reg c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_Less_Imm n c c0 = arm7_enc (JumpCmp Less n (Imm c) c0) -/
def arm7_enc_JumpCmp_Less_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp asm.Less n (Imm c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_Equal_Reg n c c0 = arm7_enc (JumpCmp Equal n (Reg c) c0) -/
def arm7_enc_JumpCmp_Equal_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp asm.Equal n (Reg c) c0)

/- HOL4: ∀n c c0. arm7_enc_JumpCmp_Equal_Imm n c c0 = arm7_enc (JumpCmp Equal n (Imm c) c0) -/
def arm7_enc_JumpCmp_Equal_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm7_enc (JumpCmp asm.Equal n (Imm c) c0)

/- HOL4: ∀c. arm7_enc_Jump c = arm7_enc (Jump c) -/
def arm7_enc_Jump (c : Int) : List (word (Fin 8)) := arm7_enc (Jump c)

/- HOL4: ∀a b. arm7_enc_FPToInt a b = arm7_enc (Inst (FP (FPToInt a b))) -/
def arm7_enc_FPToInt (a : Nat) (b : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPToInt a b)))

/- HOL4: ∀a b c. arm7_enc_FPSub a b c = arm7_enc (Inst (FP (FPSub a b c))) -/
def arm7_enc_FPSub (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPSub a b c)))

/- HOL4: ∀a b. arm7_enc_FPSqrt a b = arm7_enc (Inst (FP (FPSqrt a b))) -/
def arm7_enc_FPSqrt (a : Nat) (b : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPSqrt a b)))

/- HOL4: ∀a b. arm7_enc_FPNeg a b = arm7_enc (Inst (FP (FPNeg a b))) -/
def arm7_enc_FPNeg (a : Nat) (b : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPNeg a b)))

/- HOL4: ∀a b c. arm7_enc_FPMul a b c = arm7_enc (Inst (FP (FPMul a b c))) -/
def arm7_enc_FPMul (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPMul a b c)))

/- HOL4: ∀a b c. arm7_enc_FPMovToReg a b c = arm7_enc (Inst (FP (FPMovToReg a b c))) -/
def arm7_enc_FPMovToReg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (FP (FPMovToReg a b c)))

/- HOL4: ∀a b c. arm7_enc_FPMovFromReg a b c = arm7_enc (Inst (FP (FPMovFromReg a b c))) -/
def arm7_enc_FPMovFromReg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (FP (FPMovFromReg a b c)))

/- HOL4: ∀a b. arm7_enc_FPMov a b = arm7_enc (Inst (FP (FPMov a b))) -/
def arm7_enc_FPMov (a : Nat) (b : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPMov a b)))

/- HOL4: ∀a b c. arm7_enc_FPLessEqual a b c = arm7_enc (Inst (FP (FPLessEqual a b c))) -/
def arm7_enc_FPLessEqual (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (FP (FPLessEqual a b c)))

/- HOL4: ∀a b c. arm7_enc_FPLess a b c = arm7_enc (Inst (FP (FPLess a b c))) -/
def arm7_enc_FPLess (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPLess a b c)))

/- HOL4: ∀a b. arm7_enc_FPFromInt a b = arm7_enc (Inst (FP (FPFromInt a b))) -/
def arm7_enc_FPFromInt (a : Nat) (b : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPFromInt a b)))

/- HOL4: ∀a b c. arm7_enc_FPFma a b c = arm7_enc (Inst (FP (FPFma a b c))) -/
def arm7_enc_FPFma (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPFma a b c)))

/- HOL4: ∀a b c. arm7_enc_FPEqual a b c = arm7_enc (Inst (FP (FPEqual a b c))) -/
def arm7_enc_FPEqual (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (FP (FPEqual a b c)))

/- HOL4: ∀a b c. arm7_enc_FPDiv a b c = arm7_enc (Inst (FP (FPDiv a b c))) -/
def arm7_enc_FPDiv (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPDiv a b c)))

/- HOL4: ∀a b c. arm7_enc_FPAdd a b c = arm7_enc (Inst (FP (FPAdd a b c))) -/
def arm7_enc_FPAdd (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPAdd a b c)))

/- HOL4: ∀a b. arm7_enc_FPAbs a b = arm7_enc (Inst (FP (FPAbs a b))) -/
def arm7_enc_FPAbs (a : Nat) (b : Nat) : List (word (Fin 8)) := arm7_enc (Inst (FP (FPAbs a b)))

/- HOL4: ∀n c. arm7_enc_Const n c = arm7_enc (Inst (Const n c)) -/
def arm7_enc_Const (n : Nat) (c : Int) : List (word (Fin 8)) := arm7_enc (Inst (Const n c))

/- HOL4: ∀c. arm7_enc_Call c = arm7_enc (Call c) -/
def arm7_enc_Call (c : Int) : List (word (Fin 8)) := arm7_enc (Call c)

/- HOL4: ∀a b c. arm7_enc_Arith_Xor_Reg a b c = arm7_enc (Inst (Arith (Binop Xor a b (Reg c)))) -/
def arm7_enc_Arith_Xor_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (Binop asm.Xor a b (Reg c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Xor_Imm a b c = arm7_enc (Inst (Arith (Binop Xor a b (Imm c)))) -/
def arm7_enc_Arith_Xor_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (Binop asm.Xor a b (Imm c))))

/- HOL4: ∀a b c d. arm7_enc_Arith_SubOverflow a b c d = arm7_enc (Inst (Arith (SubOverflow a b c d))) -/
def arm7_enc_Arith_SubOverflow (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (SubOverflow a b c d)))

/- HOL4: ∀a b c. arm7_enc_Arith_Sub_Reg a b c = arm7_enc (Inst (Arith (Binop Sub a b (Reg c)))) -/
def arm7_enc_Arith_Sub_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (Binop asm.Sub a b (Reg c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Sub_Imm a b c = arm7_enc (Inst (Arith (Binop Sub a b (Imm c)))) -/
def arm7_enc_Arith_Sub_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (Binop asm.Sub a b (Imm c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Ror_Reg a b c = arm7_enc (Inst (Arith (Shift Ror a b (Reg c)))) -/
def arm7_enc_Arith_Ror_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (asm.Shift Ror a b (Reg c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Ror_Imm a b c = arm7_enc (Inst (Arith (Shift Ror a b (Imm c)))) -/
def arm7_enc_Arith_Ror_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (asm.Shift Ror a b (Imm c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Or_Reg a b c = arm7_enc (Inst (Arith (Binop Or a b (Reg c)))) -/
def arm7_enc_Arith_Or_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (Binop asm.Or a b (Reg c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Or_Imm a b c = arm7_enc (Inst (Arith (Binop Or a b (Imm c)))) -/
def arm7_enc_Arith_Or_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (Binop asm.Or a b (Imm c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Lsr_Reg a b c = arm7_enc (Inst (Arith (Shift Lsr a b (Reg c)))) -/
def arm7_enc_Arith_Lsr_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (asm.Shift Lsr a b (Reg c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Lsr_Imm a b c = arm7_enc (Inst (Arith (Shift Lsr a b (Imm c)))) -/
def arm7_enc_Arith_Lsr_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (asm.Shift Lsr a b (Imm c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Lsl_Reg a b c = arm7_enc (Inst (Arith (Shift Lsl a b (Reg c)))) -/
def arm7_enc_Arith_Lsl_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (asm.Shift Lsl a b (Reg c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Lsl_Imm a b c = arm7_enc (Inst (Arith (Shift Lsl a b (Imm c)))) -/
def arm7_enc_Arith_Lsl_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (asm.Shift Lsl a b (Imm c))))

/- HOL4: ∀a b c d. arm7_enc_Arith_LongMul a b c d = arm7_enc (Inst (Arith (LongMul a b c d))) -/
def arm7_enc_Arith_LongMul (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (LongMul a b c d)))

/- HOL4: ∀a b c d e. arm7_enc_Arith_LongDiv a b c d e = arm7_enc (Inst (Arith (LongDiv a b c d e))) -/
def arm7_enc_Arith_LongDiv (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (LongDiv a b c d e)))

/- HOL4: ∀a b c d. arm7_enc_Arith_IMul a b c d = arm7_enc (Inst (Arith (IMul a b c d))) -/
def arm7_enc_Arith_IMul (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (IMul a b c d)))

/- HOL4: ∀a b c d. arm7_enc_Arith_IDiv a b c d = arm7_enc (Inst (Arith (IDiv a b c d))) -/
def arm7_enc_Arith_IDiv (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (IDiv a b c d)))

/- HOL4: ∀a b c. arm7_enc_Arith_Div a b c = arm7_enc (Inst (Arith (Div a b c))) -/
def arm7_enc_Arith_Div (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (asm.Div a b c)))

/- HOL4: ∀a b c. arm7_enc_Arith_Asr_Reg a b c = arm7_enc (Inst (Arith (Shift Asr a b (Reg c)))) -/
def arm7_enc_Arith_Asr_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (asm.Shift Asr a b (Reg c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Asr_Imm a b c = arm7_enc (Inst (Arith (Shift Asr a b (Imm c)))) -/
def arm7_enc_Arith_Asr_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (asm.Shift Asr a b (Imm c))))

/- HOL4: ∀a b c. arm7_enc_Arith_And_Reg a b c = arm7_enc (Inst (Arith (Binop And a b (Reg c)))) -/
def arm7_enc_Arith_And_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (Binop asm.And a b (Reg c))))

/- HOL4: ∀a b c. arm7_enc_Arith_And_Imm a b c = arm7_enc (Inst (Arith (Binop And a b (Imm c)))) -/
def arm7_enc_Arith_And_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (Binop asm.And a b (Imm c))))

/- HOL4: ∀a b c d. arm7_enc_Arith_AddOverflow a b c d = arm7_enc (Inst (Arith (AddOverflow a b c d))) -/
def arm7_enc_Arith_AddOverflow (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (AddOverflow a b c d)))

/- HOL4: ∀a b c d. arm7_enc_Arith_AddCarry a b c d = arm7_enc (Inst (Arith (AddCarry a b c d))) -/
def arm7_enc_Arith_AddCarry (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (AddCarry a b c d)))

/- HOL4: ∀a b c. arm7_enc_Arith_Add_Reg a b c = arm7_enc (Inst (Arith (Binop Add a b (Reg c)))) -/
def arm7_enc_Arith_Add_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (Binop asm.Add a b (Reg c))))

/- HOL4: ∀a b c. arm7_enc_Arith_Add_Imm a b c = arm7_enc (Inst (Arith (Binop Add a b (Imm c)))) -/
def arm7_enc_Arith_Add_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm7_enc (Inst (asm.Arith (Binop asm.Add a b (Imm c))))

end arm7Prog
