import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog6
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

/- HOL4: arm7_enc_fpdiv_v =
  Closure (merge_env arm7Prog_env_67 (merge_env ag32Prog_env_72 init_env)) «v1»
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
                                               Lit (Word64 0xEE800B0000000000w)]]]]]]]; Lit (Word64 32w)]]];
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
                                                  Lit (Word64 0xEE800B00000000w)]]]]]]]; Lit (Word64 32w)]]];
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
                                                     Lit (Word64 0xEE8000000000w)]]]]]]]; Lit (Word64 32w)]]];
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
def arm7_enc_fpdiv_v : v :=
  Closure (merge_env arm7Prog_env_67 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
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
                                                        Lit (Word64 (n2w 17185748272673718272))]]]]]]],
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
                                                            Lit (Word64 (n2w 67131829190131712))]]]]]]],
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
                                                                Lit (Word64 (n2w 262233523224576))]]]]]]],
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

/- HOL4: arm7Prog_env_68 = write «arm7_enc_fpdiv» arm7_enc_fpdiv_v arm7Prog_env_67 -/
def arm7Prog_env_68 : sem_env v := write (implode (lit "arm7_enc_fpdiv")) arm7_enc_fpdiv_v arm7Prog_env_67

/- HOL4: arm7_enc_fpmov_v =
  Closure (merge_env arm7Prog_env_68 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]]]];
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
                                         Lit (Word64 12w)]; Lit (Word64 0xEEB00B4000000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                            Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)]]]];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                     Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 40w)];
                                            Lit (Word64 32w)]; Lit (Word64 0xEEB00B00000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)]]]];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                       Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                        Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 48w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xEEB000000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                     Lit (Word64 56w)]; Lit (Word64 32w)]; Lit (Word64 0xEE00000000w)]]]]];
                                Lit (Word64 32w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])) -/
def arm7_enc_fpmov_v : v :=
  Closure (merge_env arm7Prog_env_68 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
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
                                                            [Ident («namespace».Short (implode (lit "v2")))],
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
                                              Lit (Word64 (n2w 17199259346433736704))]]]]],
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
                                                                            («namespace».Short (implode (lit "v2")))],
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
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word8 (n2w 3))]]]],
                                                                      Lit (Word64 (n2w 3))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 12))],
                                                          Lit (Word64 (n2w 40))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 67184605748264960))]]]]],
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
                                                                                  (implode (lit "v2")))],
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
                                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2")))],
                                                                                              Lit (Word8 (n2w 3))],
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
                                                              Lit (Word64 (n2w 48))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 262439681654784))]]]]],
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
                                                                                      (implode (lit "v2")))],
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
                                                                                                (FromTo IntT (WordT W8))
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
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 7))],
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
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [Lit (Word8 (n2w 120)),
                                                                                          App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v1")))],
                                                                                              Lit (Word8 (n2w 3))]]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 12))],
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1022202216448))]]]]],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: arm7Prog_env_69 = write «arm7_enc_fpmov» arm7_enc_fpmov_v arm7Prog_env_68 -/
def arm7Prog_env_69 : sem_env v := write (implode (lit "arm7_enc_fpmov")) arm7_enc_fpmov_v arm7Prog_env_68

/- HOL4: arm7_enc_fptoint_v =
  Closure (merge_env arm7Prog_env_69 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]]]];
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]]]];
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
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)]]]];
                                               Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                      Lit (Word64 0xEEBD0B4000000000w)]]]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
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
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                            Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                            Lit (Word64 22w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)]]]];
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
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 4w)]; Lit (Word8 3w)]]]];
                                                        Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)]; Lit (Word64 0xEEBD0B00000000w)]]]]];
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
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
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
                                                                [Lit (Word8 8w);
                                                                 App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v2»)]; Lit (Word8 3w)];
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
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 4w)]; Lit (Word8 3w)]]]];
                                                           Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                  Lit (Word64 48w)]; Lit (Word64 32w)]; Lit (Word64 0xEEBD00000000w)]]]]];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                     Lit (Word64 32w)]; Lit (Word64 22w)]; Lit (Word64 56w)];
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
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)];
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
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 4w)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                     Lit (Word64 56w)]; Lit (Word64 32w)]; Lit (Word64 0xEE00000000w)]]]]];
                                Lit (Word64 32w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])) -/
def arm7_enc_fptoint_v : v :=
  Closure (merge_env arm7Prog_env_69 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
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
                                                            [Ident («namespace».Short (implode (lit "v2")))],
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
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v1")))],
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
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 4))],
                                                                          Lit (Word8 (n2w 3))]]]],
                                                          Lit (Word64 (n2w 3))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 12))],
                                              Lit (Word64 (n2w 17202918521130975232))]]]]],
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
                                                                            («namespace».Short (implode (lit "v2")))],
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
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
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
                                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                          Lit (Word8 (n2w 4))],
                                                                                      Lit (Word8 (n2w 3))]]]],
                                                                      Lit (Word64 (n2w 3))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 12))],
                                                          Lit (Word64 (n2w 40))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 67198899399426048))]]]]],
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
                                                                                  (implode (lit "v2")))],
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
                                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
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
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2")))],
                                                                                              Lit (Word8 (n2w 3))],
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
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [Lit (Word8 (n2w 120)),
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
                                                                                                              "v1")))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 4))],
                                                                                          Lit (Word8 (n2w 3))]]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 12))],
                                                              Lit (Word64 (n2w 48))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 262495516229632))]]]]],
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
                                                                                      (implode (lit "v2")))],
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
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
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
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 7))],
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
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [Lit (Word8 (n2w 120)),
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
                                                                                                  Lit (Word8 (n2w 4))],
                                                                                              Lit (Word8 (n2w 3))]]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 12))],
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1022202216448))]]]]],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: arm7Prog_env_70 = write «arm7_enc_fptoint» arm7_enc_fptoint_v arm7Prog_env_69 -/
def arm7Prog_env_70 : sem_env v := write (implode (lit "arm7_enc_fptoint")) arm7_enc_fptoint_v arm7Prog_env_69

/- HOL4: arm7_enc_fpfromint_v =
  Closure (merge_env arm7Prog_env_70 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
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
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                  Lit (Word8 4w)]; Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                Lit (Word64 32w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 8w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]]]];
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
                                                       [Lit (Word8 120w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                           Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                         Lit (Word64 12w)]; Lit (Word64 0xEEB80BC000000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)]]]];
                                            Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                            Lit (Word64 5w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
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
                                                                [Lit (Word8 120w);
                                                                 App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                     Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 40w)];
                                            Lit (Word64 32w)]; Lit (Word64 0xEEB80B00000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)]]]];
                                               Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 48w)]; Lit (Word64 32w)];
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
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                 Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                               Lit (Word64 5w)]; Lit (Word64 48w)]; Lit (Word64 32w)];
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
                                                                   [Lit (Word8 120w);
                                                                    App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                       Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                        Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 48w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xEEB800000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)]]]];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                    Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                     Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 56w)];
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
                                                                      [Lit (Word8 120w);
                                                                       App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                     Lit (Word64 56w)]; Lit (Word64 32w)]; Lit (Word64 0xEE00000000w)]]]]];
                                Lit (Word64 32w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])) -/
def arm7_enc_fpfromint_v : v :=
  Closure (merge_env arm7Prog_env_70 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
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
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 4))],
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
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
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
                                              Lit (Word64 (n2w 17201511696003235840))]]]]],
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
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 4))],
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
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))],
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
                                                                            [Lit (Word8 (n2w 8)),
                                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word8 (n2w 3))]]]],
                                                                      Lit (Word64 (n2w 3))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 12))],
                                                          Lit (Word64 (n2w 40))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 67193401841287168))]]]]],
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
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v2")))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 4))],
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
                                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v2")))],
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
                                                                                                (FromTo IntT (WordT W8))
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
                                                              Lit (Word64 (n2w 48))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 262474041393152))]]]]],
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
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 4))],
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
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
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
                                                                                                              "v1")))],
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
                                                                                        [Lit (Word8 (n2w 120)),
                                                                                          App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v1")))],
                                                                                              Lit (Word8 (n2w 3))]]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 12))],
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1022202216448))]]]]],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: arm7Prog_env_71 = write «arm7_enc_fpfromint» arm7_enc_fpfromint_v arm7Prog_env_70 -/
def arm7Prog_env_71 : sem_env v :=
  write (implode (lit "arm7_enc_fpfromint")) arm7_enc_fpfromint_v arm7Prog_env_70

/- HOL4: arm7_enc_fpmovtoreg_v =
  Closure (merge_env arm7Prog_env_71 (merge_env ag32Prog_env_72 init_env)) «v1»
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
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]]];
                                            Lit (Word64 4w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]]];
                                               Lit (Word64 4w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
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
                                         Lit (Word64 0xEC500B1000000000w)]]]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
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
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                               Lit (Word64 12w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
                                      App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                 Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                                  Lit (Word64 16w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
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
                                                  Lit (Word64 40w)]; Lit (Word64 32w)]; Lit (Word64 0xEC500B00000000w)]]]]];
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
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                                  Lit (Word64 12w)]; Lit (Word64 48w)]; Lit (Word64 32w)];
                                         App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT)
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                    Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                        Lit (Word64 32w)]; Lit (Word64 16w)]; Lit (Word64 48w)];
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
                                                                                  [Var (Short «v3»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                                     Lit (Word64 48w)]; Lit (Word64 32w)]; Lit (Word64 0xEC5000000000w)]]]]];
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
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                        Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 56w)];
                                               Lit (Word64 32w)];
                                            App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64))
                                                                [App (FromTo (WordT W8) IntT)
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                       Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                           Lit (Word64 32w)]; Lit (Word64 16w)]; Lit (Word64 56w)];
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
                                                                                     [Var (Short «v3»)]; Lit (Word8 3w)];
                                                                                Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                                 Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                                        Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xEC00000000w)]]]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_fpmovtoreg_v : v :=
  Closure (merge_env arm7Prog_env_71 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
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
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                                Lit (Word8 (n2w 4))]]],
                                                    Lit (Word64 (n2w 4))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 12))],
                                        App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                                    Lit (Word8 (n2w 4))]]],
                                                        Lit (Word64 (n2w 4))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 16))],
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
                                                Lit (Word64 (n2w 17028122354435227648))]]]]],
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
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Lit (Word8 (n2w 4))]]],
                                                                Lit (Word64 (n2w 4))],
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
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word8 (n2w 4))]]],
                                                                    Lit (Word64 (n2w 4))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 16))],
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
                                                    Lit (Word64 (n2w 66516102678577152))]]]]],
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
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                Lit (Word8 (n2w 4))]]],
                                                                    Lit (Word64 (n2w 4))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 12))],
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
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word8 (n2w 4))]]],
                                                                        Lit (Word64 (n2w 4))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 16))],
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
                                                        Lit (Word64 (n2w 259828341538816))]]]]],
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
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v1")))],
                                                                                    Lit (Word8 (n2w 4))]]],
                                                                        Lit (Word64 (n2w 4))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 12))],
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
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v2")))],
                                                                                        Lit (Word8 (n2w 4))]]],
                                                                            Lit (Word64 (n2w 4))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 16))],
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
                                                            Lit (Word64 (n2w 1013612281856))]]]]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_72 = write «arm7_enc_fpmovtoreg» arm7_enc_fpmovtoreg_v arm7Prog_env_71 -/
def arm7Prog_env_72 : sem_env v :=
  write (implode (lit "arm7_enc_fpmovtoreg")) arm7_enc_fpmovtoreg_v arm7Prog_env_71

/- HOL4: arm7_enc_fpmovfromreg_v =
  Closure (merge_env arm7Prog_env_72 (merge_env ag32Prog_env_72 init_env)) «v1»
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
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]]]];
                                      Lit (Word64 3w)]; Lit (Word64 32w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]]];
                                            Lit (Word64 4w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]]];
                                               Lit (Word64 4w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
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
                                                  Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                         Lit (Word64 0xEC400B1000000000w)]]]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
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
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                               Lit (Word64 12w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
                                      App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                 Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                                  Lit (Word64 16w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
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
                                                  Lit (Word64 40w)]; Lit (Word64 32w)]; Lit (Word64 0xEC400B00000000w)]]]]];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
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
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                 Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                                  Lit (Word64 12w)]; Lit (Word64 48w)]; Lit (Word64 32w)];
                                         App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT)
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                    Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                        Lit (Word64 32w)]; Lit (Word64 16w)]; Lit (Word64 48w)];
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
                                                                                  [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                                     Lit (Word64 48w)]; Lit (Word64 32w)]; Lit (Word64 0xEC4000000000w)]]]]];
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
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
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
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                    Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                        Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 56w)];
                                               Lit (Word64 32w)];
                                            App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64))
                                                                [App (FromTo (WordT W8) IntT)
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                       Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                           Lit (Word64 32w)]; Lit (Word64 16w)]; Lit (Word64 56w)];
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
                                                                                     [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                                Lit (Word8 7w)]; Lit (Word8 3w)]]]];
                                                                 Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                                        Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xEC00000000w)]]]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_fpmovfromreg_v : v :=
  Closure (merge_env arm7Prog_env_72 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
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
                                                              [Ident («namespace».Short (implode (lit "v1")))],
                                                            Lit (Word8 (n2w 3))]]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                                Lit (Word8 (n2w 4))]]],
                                                    Lit (Word64 (n2w 4))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 12))],
                                        App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                                    Lit (Word8 (n2w 4))]]],
                                                        Lit (Word64 (n2w 4))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 16))],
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
                                                                                            (implode (lit "v1")))],
                                                                                    Lit (Word8 (n2w 3))],
                                                                                Lit (Word8 (n2w 7))],
                                                                            Lit (Word8 (n2w 3))]]]],
                                                            Lit (Word64 (n2w 3))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 5))],
                                                Lit (Word64 (n2w 17023618754807857152))]]]]],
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
                                                                              («namespace».Short (implode (lit "v1")))],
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
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v2")))],
                                                                            Lit (Word8 (n2w 4))]]],
                                                                Lit (Word64 (n2w 4))],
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
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word8 (n2w 4))]]],
                                                                    Lit (Word64 (n2w 4))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 16))],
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
                                                                                                          (lit "v1")))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 7))],
                                                                                        Lit (Word8 (n2w 3))]]]],
                                                                        Lit (Word64 (n2w 3))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 5))],
                                                            Lit (Word64 (n2w 40))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 66498510492532736))]]]]],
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
                                                                                    (implode (lit "v1")))],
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
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word8 (n2w 4))]]],
                                                                    Lit (Word64 (n2w 4))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 12))],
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
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3")))],
                                                                                    Lit (Word8 (n2w 4))]]],
                                                                        Lit (Word64 (n2w 4))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 16))],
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
                                                                                                                "v1")))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
                                                                                                Lit (Word8 (n2w 7))],
                                                                                            Lit (Word8 (n2w 3))]]]],
                                                                            Lit (Word64 (n2w 3))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 5))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 259759622062080))]]]]],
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
                                                                                        (implode (lit "v1")))],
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
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word8 (n2w 4))]]],
                                                                        Lit (Word64 (n2w 4))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 12))],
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
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v3")))],
                                                                                        Lit (Word8 (n2w 4))]]],
                                                                            Lit (Word64 (n2w 4))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 16))],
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
                                                                    Lit (Word64 (n2w 56))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 1013612281856))]]]]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_73 = write «arm7_enc_fpmovfromreg» arm7_enc_fpmovfromreg_v arm7Prog_env_72 -/
def arm7Prog_env_73 : sem_env v :=
  write (implode (lit "arm7_enc_fpmovfromreg")) arm7_enc_fpmovfromreg_v arm7Prog_env_72

end arm7Prog
