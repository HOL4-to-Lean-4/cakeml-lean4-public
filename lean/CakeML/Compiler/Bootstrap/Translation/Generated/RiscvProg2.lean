import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg1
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

/- HOL4: riscv_enc_jumpcmp_test_imm_v =
  Closure (merge_env riscvProg_env_7 (merge_env arm8Prog_env_71 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFF004w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                    Lit (Word64 4095w)]))
             (Con (SOME (Short «::»))
                [Lit (Word8 147w);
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 127w)];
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
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                               Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 128w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [If
                                        (App (Arith Not BoolT)
                                           [App (Test Equal (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0x4000000000000000w);
                                                  App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 1w)]; Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                     Lit (Word64 0xFFE0000000000000w)]]; Lit (Word64 0w)]])
                                        (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 7w)]]; Lit (Word8 99w)];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 15w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]; Lit (Word64 0xFFE0000000000000w)];
                                                           Lit (Word64 52w)]; Lit (Word64 52w)];
                                                     Lit (Word64 0xFF0000000000000w)]; Lit (Word64 52w)]]];
                                         Lit (Word8 0w)]]; Lit (Word8 128w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 128w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [If
                                                 (App (Arith Not BoolT)
                                                    [App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x8000000000000000w);
                                                           App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]; Lit (Word64 0xFFE0000000000000w)]];
                                                        Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                               Lit (Word8 7w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 126w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                                       Lit (Word64 0xFFE0000000000000w)];
                                                                    Lit (Word64 56w)]; Lit (Word64 52w)];
                                                              Lit (Word64 0x7F0000000000000w)]; Lit (Word64 52w)]]];
                                                  Lit (Word8 0w)]; Lit (Word8 1w)]]]; Con (SOME (Short «[]»)) []]]]]]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 147w);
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 127w)];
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
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                               Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 99w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 148w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 111w);
                                         Con (SOME (Short «::»))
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
                                                                      [App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)];
                                                                       Lit (Word64 55w)]; Lit (Word64 44w)];
                                                                 Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]];
                                                     Lit (Word8 0w)]; Lit (Word8 4w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 16w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [If
                                                          (App (Arith Not BoolT)
                                                             [App (Test Equal (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 0x40000000000000w);
                                                                    App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFC00000000000w)]];
                                                                 Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                        Lit (Word8 4w)]];
                                                  App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 224w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (Arith Add (WordT W64))
                                                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                                                     [App (Arith And (WordT W64))
                                                                                        [App
                                                                                           (Arith (Shift Lsr)
                                                                                              (WordT W64))
                                                                                           [App
                                                                                              (FromTo IntT (WordT W64))
                                                                                              [Var (Short «v2»)];
                                                                                            Lit (Word64 1w)];
                                                                                         Lit (Word64 0xFFFFFw)];
                                                                                      Lit (Word64 44w)];
                                                                                   Lit (Word64 0xFFFFC00000000000w)];
                                                                                Lit (Word64 44w)]; Lit (Word64 44w)];
                                                                          Lit (Word64 0x700000000000w)];
                                                                       Lit (Word64 44w)]]]; Lit (Word8 0w)];
                                                           Lit (Word8 5w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 15w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 59w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0x1F00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]];
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 128w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [If
                                                             (App (Arith Not BoolT)
                                                                [App (Test Equal (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 0x8000000000000000w);
                                                                       App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)]];
                                                                    Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                           Lit (Word8 7w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 127w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 47w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFF00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]])))) -/
def riscv_enc_jumpcmp_test_imm_v : v :=
  Closure (merge_env riscvProg_env_7 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709547524))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                Lit (Word64 (n2w 4095))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 147)),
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 127))],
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
                                                            [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 4))],
                                              Lit (Word64 (n2w 255))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 128)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [If
                                            (App (ast.Arith ast.Not BoolT)
                                              [App (ast.Test ast.Equal (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 4611686018427387904)),
                                                        App (ast.Arith ast.Add (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (Word64 (n2w 1))],
                                                                    Lit (Word64 (n2w 4095))],
                                                                Lit (Word64 (n2w 52))],
                                                            Lit (Word64 (n2w 18437736874454810624))]],
                                                    Lit (Word64 (n2w 0))]])
                                            (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                          Lit (Word8 (n2w 7))]],
                                  Lit (Word8 (n2w 99))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [Lit (Word8 (n2w 15)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
                                                                                      Lit (Word64 (n2w 1))],
                                                                                  Lit (Word64 (n2w 4095))],
                                                                              Lit (Word64 (n2w 52))],
                                                                          Lit (Word64 (n2w 18437736874454810624))],
                                                                      Lit (Word64 (n2w 52))],
                                                                  Lit (Word64 (n2w 52))],
                                                              Lit (Word64 (n2w 1148417904979476480))],
                                                          Lit (Word64 (n2w 52))]]],
                                              Lit (Word8 (n2w 0))]],
                                      Lit (Word8 (n2w 128))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 15)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 128)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [If
                                                        (App (ast.Arith ast.Not BoolT)
                                                          [App (ast.Test ast.Equal (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word64 (n2w 1))],
                                                                                Lit (Word64 (n2w 4095))],
                                                                            Lit (Word64 (n2w 52))],
                                                                        Lit (Word64 (n2w 18437736874454810624))]],
                                                                Lit (Word64 (n2w 0))]])
                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                      Lit (Word8 (n2w 7))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 126)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v2")))],
                                                                                                  Lit (Word64 (n2w 1))],
                                                                                              Lit (Word64 (n2w 4095))],
                                                                                          Lit (Word64 (n2w 52))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 18437736874454810624))],
                                                                                  Lit (Word64 (n2w 56))],
                                                                              Lit (Word64 (n2w 52))],
                                                                          Lit (Word64 (n2w 571957152676052992))],
                                                                      Lit (Word64 (n2w 52))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Lit (Word8 (n2w 1))]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 147)),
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 127))],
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
                                                            [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 4))],
                                              Lit (Word64 (n2w 255))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 99)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 148)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 15)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 111)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 240)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2")))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 1))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w 1048575))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w
                                                                                                18446673704965373952))],
                                                                                      Lit (Word64 (n2w 55))],
                                                                                  Lit (Word64 (n2w 44))],
                                                                              Lit (Word64 (n2w 263882790666240))],
                                                                          Lit (Word64 (n2w 44))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Lit (Word8 (n2w 4))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith ast.Or (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [Lit (Word8 (n2w 16)),
                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [If
                                                                    (App (ast.Arith ast.Not BoolT)
                                                                      [App (ast.Test ast.Equal (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [Lit (Word64 (n2w 18014398509481984)),
                                                                                App (ast.Arith ast.Add (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith ast.And
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W64))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2")))],
                                                                                                Lit (Word64 (n2w 1))],
                                                                                            Lit (Word64 (n2w 1048575))],
                                                                                        Lit (Word64 (n2w 44))],
                                                                                    Lit
                                                                                      (Word64
                                                                                        (n2w 18446673704965373952))]],
                                                                            Lit (Word64 (n2w 0))]])
                                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                  Lit (Word8 (n2w 4))]],
                                                          App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 224)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [App (FromTo (WordT W64) IntT)
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith ast.Add
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
                                                                                                          (WordT W64))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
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
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v2")))],
                                                                                                                  Lit
                                                                                                                    (Word64
                                                                                                                      (n2w
                                                                                                                        1))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1048575))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                44))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w
                                                                                                            18446673704965373952))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 44))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w 123145302310912))],
                                                                                      Lit (Word64 (n2w 44))]]],
                                                                          Lit (Word8 (n2w 0))],
                                                                      Lit (Word8 (n2w 5))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 15)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 59))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64 (n2w 545357767376896))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 128)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [If
                                                                        (App (ast.Arith ast.Not BoolT)
                                                                          [App (ast.Test ast.Equal (WordT W64))
                                                                              [App (ast.Arith ast.And (WordT W64))
                                                                                  [Lit
                                                                                      (Word64
                                                                                        (n2w 9223372036854775808)),
                                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsr)
                                                                                                    (WordT W64))
                                                                                                  [App
                                                                                                      (FromTo IntT
                                                                                                        (WordT W64))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2")))],
                                                                                                    Lit
                                                                                                      (Word64 (n2w 1))],
                                                                                                Lit
                                                                                                  (Word64
                                                                                                    (n2w 1048575))],
                                                                                            Lit (Word64 (n2w 44))],
                                                                                        Lit
                                                                                          (Word64
                                                                                            (n2w
                                                                                              18446673704965373952))]],
                                                                                Lit (Word64 (n2w 0))]])
                                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                      Lit (Word8 (n2w 7))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 127)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 47))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 4486007441326080))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]))))

/- HOL4: riscvProg_env_8 = write «riscv_enc_jumpcmp_test_imm» riscv_enc_jumpcmp_test_imm_v riscvProg_env_7 -/
def riscvProg_env_8 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_test_imm")) riscv_enc_jumpcmp_test_imm_v riscvProg_env_7

/- HOL4: riscv_enc_jumpcmp_less_imm_v =
  Closure (merge_env riscvProg_env_8 (merge_env arm8Prog_env_71 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFF004w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                    Lit (Word64 4095w)]))
             (Con (SOME (Short «::»))
                [Lit (Word8 147w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 111w);
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                            Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 128w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [If
                                        (App (Arith Not BoolT)
                                           [App (Test Equal (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0x4000000000000000w);
                                                  App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 1w)]; Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                     Lit (Word64 0xFFE0000000000000w)]]; Lit (Word64 0w)]])
                                        (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 7w)]]; Lit (Word8 99w)];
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
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]];
                                   App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Add (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                       Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                                 Lit (Word64 0xFFE0000000000000w)]; Lit (Word64 52w)];
                                                           Lit (Word64 52w)]; Lit (Word64 0xFF0000000000000w)];
                                                     Lit (Word64 52w)]]]; Lit (Word8 0w)]]; Lit (Word8 64w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]]; Lit (Word8 240w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 128w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [If
                                                 (App (Arith Not BoolT)
                                                    [App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x8000000000000000w);
                                                           App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]; Lit (Word64 0xFFE0000000000000w)]];
                                                        Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                               Lit (Word8 7w)]];
                                         App (Arith Or (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 126w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                             Lit (Word64 52w)];
                                                                          Lit (Word64 0xFFE0000000000000w)];
                                                                       Lit (Word64 56w)]; Lit (Word64 52w)];
                                                                 Lit (Word64 0x7F0000000000000w)]; Lit (Word64 52w)]]];
                                                     Lit (Word8 0w)]; Lit (Word8 1w)]]; Lit (Word8 1w)]];
                                      Con (SOME (Short «[]»)) []]]]]]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 147w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 111w);
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                            Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 99w);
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
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]]; Lit (Word8 84w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]]; Lit (Word8 240w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 1w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 111w);
                                         Con (SOME (Short «::»))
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
                                                                      [App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)];
                                                                       Lit (Word64 55w)]; Lit (Word64 44w)];
                                                                 Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]];
                                                     Lit (Word8 0w)]; Lit (Word8 4w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 16w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [If
                                                          (App (Arith Not BoolT)
                                                             [App (Test Equal (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 0x40000000000000w);
                                                                    App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFC00000000000w)]];
                                                                 Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                        Lit (Word8 4w)]];
                                                  App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 224w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (Arith Add (WordT W64))
                                                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                                                     [App (Arith And (WordT W64))
                                                                                        [App
                                                                                           (Arith (Shift Lsr)
                                                                                              (WordT W64))
                                                                                           [App
                                                                                              (FromTo IntT (WordT W64))
                                                                                              [Var (Short «v2»)];
                                                                                            Lit (Word64 1w)];
                                                                                         Lit (Word64 0xFFFFFw)];
                                                                                      Lit (Word64 44w)];
                                                                                   Lit (Word64 0xFFFFC00000000000w)];
                                                                                Lit (Word64 44w)]; Lit (Word64 44w)];
                                                                          Lit (Word64 0x700000000000w)];
                                                                       Lit (Word64 44w)]]]; Lit (Word8 0w)];
                                                           Lit (Word8 5w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 15w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 59w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0x1F00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]];
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 128w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [If
                                                             (App (Arith Not BoolT)
                                                                [App (Test Equal (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 0x8000000000000000w);
                                                                       App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)]];
                                                                    Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                           Lit (Word8 7w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 127w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 47w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFF00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]])))) -/
def riscv_enc_jumpcmp_less_imm_v : v :=
  Closure (merge_env riscvProg_env_8 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709547524))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                Lit (Word64 (n2w 4095))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 147)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 111)),
                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 0))],
                                                  Lit (Word64 (n2w 15))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 4))],
                                              Lit (Word64 (n2w 255))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 128)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [If
                                            (App (ast.Arith ast.Not BoolT)
                                              [App (ast.Test ast.Equal (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 4611686018427387904)),
                                                        App (ast.Arith ast.Add (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (Word64 (n2w 1))],
                                                                    Lit (Word64 (n2w 4095))],
                                                                Lit (Word64 (n2w 52))],
                                                            Lit (Word64 (n2w 18437736874454810624))]],
                                                    Lit (Word64 (n2w 0))]])
                                            (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                          Lit (Word8 (n2w 7))]],
                                  Lit (Word8 (n2w 99))],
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 8))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))]],
                                      App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 15)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.And (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.Add (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v2")))],
                                                                                          Lit (Word64 (n2w 1))],
                                                                                      Lit (Word64 (n2w 4095))],
                                                                                  Lit (Word64 (n2w 52))],
                                                                              Lit (Word64 (n2w 18437736874454810624))],
                                                                          Lit (Word64 (n2w 52))],
                                                                      Lit (Word64 (n2w 52))],
                                                                  Lit (Word64 (n2w 1148417904979476480))],
                                                              Lit (Word64 (n2w 52))]]],
                                                  Lit (Word8 (n2w 0))]],
                                          Lit (Word8 (n2w 64))]],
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 120))],
                                                  Lit (Word8 (n2w 3))]],
                                          Lit (Word8 (n2w 240))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 128)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [If
                                                        (App (ast.Arith ast.Not BoolT)
                                                          [App (ast.Test ast.Equal (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word64 (n2w 1))],
                                                                                Lit (Word64 (n2w 4095))],
                                                                            Lit (Word64 (n2w 52))],
                                                                        Lit (Word64 (n2w 18437736874454810624))]],
                                                                Lit (Word64 (n2w 0))]])
                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                      Lit (Word8 (n2w 7))]],
                                              App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 126)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2")))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 1))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w 4095))],
                                                                                              Lit (Word64 (n2w 52))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w
                                                                                                18437736874454810624))],
                                                                                      Lit (Word64 (n2w 56))],
                                                                                  Lit (Word64 (n2w 52))],
                                                                              Lit (Word64 (n2w 571957152676052992))],
                                                                          Lit (Word64 (n2w 52))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Lit (Word8 (n2w 1))]],
                                                  Lit (Word8 (n2w 1))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 147)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 111)),
                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 0))],
                                                  Lit (Word64 (n2w 15))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 4))],
                                              Lit (Word64 (n2w 255))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 99)),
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 8))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))]],
                                      Lit (Word8 (n2w 84))],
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 120))],
                                                  Lit (Word8 (n2w 3))]],
                                          Lit (Word8 (n2w 240))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 1)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 111)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 240)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2")))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 1))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w 1048575))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w
                                                                                                18446673704965373952))],
                                                                                      Lit (Word64 (n2w 55))],
                                                                                  Lit (Word64 (n2w 44))],
                                                                              Lit (Word64 (n2w 263882790666240))],
                                                                          Lit (Word64 (n2w 44))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Lit (Word8 (n2w 4))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith ast.Or (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [Lit (Word8 (n2w 16)),
                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [If
                                                                    (App (ast.Arith ast.Not BoolT)
                                                                      [App (ast.Test ast.Equal (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [Lit (Word64 (n2w 18014398509481984)),
                                                                                App (ast.Arith ast.Add (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith ast.And
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W64))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2")))],
                                                                                                Lit (Word64 (n2w 1))],
                                                                                            Lit (Word64 (n2w 1048575))],
                                                                                        Lit (Word64 (n2w 44))],
                                                                                    Lit
                                                                                      (Word64
                                                                                        (n2w 18446673704965373952))]],
                                                                            Lit (Word64 (n2w 0))]])
                                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                  Lit (Word8 (n2w 4))]],
                                                          App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 224)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [App (FromTo (WordT W64) IntT)
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith ast.Add
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
                                                                                                          (WordT W64))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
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
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v2")))],
                                                                                                                  Lit
                                                                                                                    (Word64
                                                                                                                      (n2w
                                                                                                                        1))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1048575))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                44))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w
                                                                                                            18446673704965373952))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 44))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w 123145302310912))],
                                                                                      Lit (Word64 (n2w 44))]]],
                                                                          Lit (Word8 (n2w 0))],
                                                                      Lit (Word8 (n2w 5))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 15)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 59))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64 (n2w 545357767376896))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 128)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [If
                                                                        (App (ast.Arith ast.Not BoolT)
                                                                          [App (ast.Test ast.Equal (WordT W64))
                                                                              [App (ast.Arith ast.And (WordT W64))
                                                                                  [Lit
                                                                                      (Word64
                                                                                        (n2w 9223372036854775808)),
                                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsr)
                                                                                                    (WordT W64))
                                                                                                  [App
                                                                                                      (FromTo IntT
                                                                                                        (WordT W64))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2")))],
                                                                                                    Lit
                                                                                                      (Word64 (n2w 1))],
                                                                                                Lit
                                                                                                  (Word64
                                                                                                    (n2w 1048575))],
                                                                                            Lit (Word64 (n2w 44))],
                                                                                        Lit
                                                                                          (Word64
                                                                                            (n2w
                                                                                              18446673704965373952))]],
                                                                                Lit (Word64 (n2w 0))]])
                                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                      Lit (Word8 (n2w 7))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 127)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 47))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 4486007441326080))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]))))

/- HOL4: riscvProg_env_9 = write «riscv_enc_jumpcmp_less_imm» riscv_enc_jumpcmp_less_imm_v riscvProg_env_8 -/
def riscvProg_env_9 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_less_imm")) riscv_enc_jumpcmp_less_imm_v riscvProg_env_8

/- HOL4: riscv_enc_jumpcmp_lower_imm_v =
  Closure (merge_env riscvProg_env_9 (merge_env arm8Prog_env_71 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFF004w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                    Lit (Word64 4095w)]))
             (Con (SOME (Short «::»))
                [Lit (Word8 147w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 111w);
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                            Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 128w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [If
                                        (App (Arith Not BoolT)
                                           [App (Test Equal (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0x4000000000000000w);
                                                  App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 1w)]; Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                     Lit (Word64 0xFFE0000000000000w)]]; Lit (Word64 0w)]])
                                        (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 7w)]]; Lit (Word8 99w)];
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
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]];
                                   App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Add (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                       Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                                 Lit (Word64 0xFFE0000000000000w)]; Lit (Word64 52w)];
                                                           Lit (Word64 52w)]; Lit (Word64 0xFF0000000000000w)];
                                                     Lit (Word64 52w)]]]; Lit (Word8 0w)]]; Lit (Word8 96w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]]; Lit (Word8 240w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 128w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [If
                                                 (App (Arith Not BoolT)
                                                    [App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x8000000000000000w);
                                                           App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]; Lit (Word64 0xFFE0000000000000w)]];
                                                        Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                               Lit (Word8 7w)]];
                                         App (Arith Or (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 126w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                             Lit (Word64 52w)];
                                                                          Lit (Word64 0xFFE0000000000000w)];
                                                                       Lit (Word64 56w)]; Lit (Word64 52w)];
                                                                 Lit (Word64 0x7F0000000000000w)]; Lit (Word64 52w)]]];
                                                     Lit (Word8 0w)]; Lit (Word8 1w)]]; Lit (Word8 1w)]];
                                      Con (SOME (Short «[]»)) []]]]]]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 147w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 111w);
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                            Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 99w);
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
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]]; Lit (Word8 116w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]]; Lit (Word8 240w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 1w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 111w);
                                         Con (SOME (Short «::»))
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
                                                                      [App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)];
                                                                       Lit (Word64 55w)]; Lit (Word64 44w)];
                                                                 Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]];
                                                     Lit (Word8 0w)]; Lit (Word8 4w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 16w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [If
                                                          (App (Arith Not BoolT)
                                                             [App (Test Equal (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 0x40000000000000w);
                                                                    App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFC00000000000w)]];
                                                                 Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                        Lit (Word8 4w)]];
                                                  App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 224w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (Arith Add (WordT W64))
                                                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                                                     [App (Arith And (WordT W64))
                                                                                        [App
                                                                                           (Arith (Shift Lsr)
                                                                                              (WordT W64))
                                                                                           [App
                                                                                              (FromTo IntT (WordT W64))
                                                                                              [Var (Short «v2»)];
                                                                                            Lit (Word64 1w)];
                                                                                         Lit (Word64 0xFFFFFw)];
                                                                                      Lit (Word64 44w)];
                                                                                   Lit (Word64 0xFFFFC00000000000w)];
                                                                                Lit (Word64 44w)]; Lit (Word64 44w)];
                                                                          Lit (Word64 0x700000000000w)];
                                                                       Lit (Word64 44w)]]]; Lit (Word8 0w)];
                                                           Lit (Word8 5w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 15w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 59w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0x1F00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]];
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 128w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [If
                                                             (App (Arith Not BoolT)
                                                                [App (Test Equal (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 0x8000000000000000w);
                                                                       App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)]];
                                                                    Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                           Lit (Word8 7w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 127w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 47w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFF00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]])))) -/
def riscv_enc_jumpcmp_lower_imm_v : v :=
  Closure (merge_env riscvProg_env_9 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709547524))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                Lit (Word64 (n2w 4095))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 147)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 111)),
                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 0))],
                                                  Lit (Word64 (n2w 15))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 4))],
                                              Lit (Word64 (n2w 255))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 128)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [If
                                            (App (ast.Arith ast.Not BoolT)
                                              [App (ast.Test ast.Equal (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 4611686018427387904)),
                                                        App (ast.Arith ast.Add (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (Word64 (n2w 1))],
                                                                    Lit (Word64 (n2w 4095))],
                                                                Lit (Word64 (n2w 52))],
                                                            Lit (Word64 (n2w 18437736874454810624))]],
                                                    Lit (Word64 (n2w 0))]])
                                            (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                          Lit (Word8 (n2w 7))]],
                                  Lit (Word8 (n2w 99))],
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 8))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))]],
                                      App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 15)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.And (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.Add (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v2")))],
                                                                                          Lit (Word64 (n2w 1))],
                                                                                      Lit (Word64 (n2w 4095))],
                                                                                  Lit (Word64 (n2w 52))],
                                                                              Lit (Word64 (n2w 18437736874454810624))],
                                                                          Lit (Word64 (n2w 52))],
                                                                      Lit (Word64 (n2w 52))],
                                                                  Lit (Word64 (n2w 1148417904979476480))],
                                                              Lit (Word64 (n2w 52))]]],
                                                  Lit (Word8 (n2w 0))]],
                                          Lit (Word8 (n2w 96))]],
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 120))],
                                                  Lit (Word8 (n2w 3))]],
                                          Lit (Word8 (n2w 240))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 128)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [If
                                                        (App (ast.Arith ast.Not BoolT)
                                                          [App (ast.Test ast.Equal (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word64 (n2w 1))],
                                                                                Lit (Word64 (n2w 4095))],
                                                                            Lit (Word64 (n2w 52))],
                                                                        Lit (Word64 (n2w 18437736874454810624))]],
                                                                Lit (Word64 (n2w 0))]])
                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                      Lit (Word8 (n2w 7))]],
                                              App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 126)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2")))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 1))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w 4095))],
                                                                                              Lit (Word64 (n2w 52))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w
                                                                                                18437736874454810624))],
                                                                                      Lit (Word64 (n2w 56))],
                                                                                  Lit (Word64 (n2w 52))],
                                                                              Lit (Word64 (n2w 571957152676052992))],
                                                                          Lit (Word64 (n2w 52))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Lit (Word8 (n2w 1))]],
                                                  Lit (Word8 (n2w 1))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 147)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 111)),
                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 0))],
                                                  Lit (Word64 (n2w 15))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 4))],
                                              Lit (Word64 (n2w 255))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 99)),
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 8))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))]],
                                      Lit (Word8 (n2w 116))],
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 120))],
                                                  Lit (Word8 (n2w 3))]],
                                          Lit (Word8 (n2w 240))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 1)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 111)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 240)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2")))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 1))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w 1048575))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w
                                                                                                18446673704965373952))],
                                                                                      Lit (Word64 (n2w 55))],
                                                                                  Lit (Word64 (n2w 44))],
                                                                              Lit (Word64 (n2w 263882790666240))],
                                                                          Lit (Word64 (n2w 44))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Lit (Word8 (n2w 4))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith ast.Or (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [Lit (Word8 (n2w 16)),
                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [If
                                                                    (App (ast.Arith ast.Not BoolT)
                                                                      [App (ast.Test ast.Equal (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [Lit (Word64 (n2w 18014398509481984)),
                                                                                App (ast.Arith ast.Add (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith ast.And
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W64))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2")))],
                                                                                                Lit (Word64 (n2w 1))],
                                                                                            Lit (Word64 (n2w 1048575))],
                                                                                        Lit (Word64 (n2w 44))],
                                                                                    Lit
                                                                                      (Word64
                                                                                        (n2w 18446673704965373952))]],
                                                                            Lit (Word64 (n2w 0))]])
                                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                  Lit (Word8 (n2w 4))]],
                                                          App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 224)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [App (FromTo (WordT W64) IntT)
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith ast.Add
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
                                                                                                          (WordT W64))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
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
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v2")))],
                                                                                                                  Lit
                                                                                                                    (Word64
                                                                                                                      (n2w
                                                                                                                        1))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1048575))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                44))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w
                                                                                                            18446673704965373952))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 44))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w 123145302310912))],
                                                                                      Lit (Word64 (n2w 44))]]],
                                                                          Lit (Word8 (n2w 0))],
                                                                      Lit (Word8 (n2w 5))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 15)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 59))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64 (n2w 545357767376896))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 128)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [If
                                                                        (App (ast.Arith ast.Not BoolT)
                                                                          [App (ast.Test ast.Equal (WordT W64))
                                                                              [App (ast.Arith ast.And (WordT W64))
                                                                                  [Lit
                                                                                      (Word64
                                                                                        (n2w 9223372036854775808)),
                                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsr)
                                                                                                    (WordT W64))
                                                                                                  [App
                                                                                                      (FromTo IntT
                                                                                                        (WordT W64))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2")))],
                                                                                                    Lit
                                                                                                      (Word64 (n2w 1))],
                                                                                                Lit
                                                                                                  (Word64
                                                                                                    (n2w 1048575))],
                                                                                            Lit (Word64 (n2w 44))],
                                                                                        Lit
                                                                                          (Word64
                                                                                            (n2w
                                                                                              18446673704965373952))]],
                                                                                Lit (Word64 (n2w 0))]])
                                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                      Lit (Word8 (n2w 7))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 127)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 47))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 4486007441326080))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]))))

/- HOL4: riscvProg_env_10 = write «riscv_enc_jumpcmp_lower_imm» riscv_enc_jumpcmp_lower_imm_v riscvProg_env_9 -/
def riscvProg_env_10 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_lower_imm")) riscv_enc_jumpcmp_lower_imm_v riscvProg_env_9

/- HOL4: riscv_enc_jumpcmp_equal_imm_v =
  Closure (merge_env riscvProg_env_10 (merge_env arm8Prog_env_71 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFF004w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                    Lit (Word64 4095w)]))
             (Con (SOME (Short «::»))
                [Lit (Word8 147w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 111w);
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                            Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 128w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [If
                                        (App (Arith Not BoolT)
                                           [App (Test Equal (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0x4000000000000000w);
                                                  App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 1w)]; Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                     Lit (Word64 0xFFE0000000000000w)]]; Lit (Word64 0w)]])
                                        (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 7w)]]; Lit (Word8 99w)];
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
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]];
                                   App (Arith And (WordT W8))
                                     [Lit (Word8 15w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]; Lit (Word64 0xFFE0000000000000w)];
                                                           Lit (Word64 52w)]; Lit (Word64 52w)];
                                                     Lit (Word64 0xFF0000000000000w)]; Lit (Word64 52w)]]];
                                         Lit (Word8 0w)]]];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]]; Lit (Word8 240w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 128w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [If
                                                 (App (Arith Not BoolT)
                                                    [App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x8000000000000000w);
                                                           App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]; Lit (Word64 0xFFE0000000000000w)]];
                                                        Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                               Lit (Word8 7w)]];
                                         App (Arith Or (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 126w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                             Lit (Word64 52w)];
                                                                          Lit (Word64 0xFFE0000000000000w)];
                                                                       Lit (Word64 56w)]; Lit (Word64 52w)];
                                                                 Lit (Word64 0x7F0000000000000w)]; Lit (Word64 52w)]]];
                                                     Lit (Word8 0w)]; Lit (Word8 1w)]]; Lit (Word8 1w)]];
                                      Con (SOME (Short «[]»)) []]]]]]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 147w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 111w);
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                            Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 99w);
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
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]]; Lit (Word8 20w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]]; Lit (Word8 240w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 1w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 111w);
                                         Con (SOME (Short «::»))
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
                                                                      [App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)];
                                                                       Lit (Word64 55w)]; Lit (Word64 44w)];
                                                                 Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]];
                                                     Lit (Word8 0w)]; Lit (Word8 4w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 16w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [If
                                                          (App (Arith Not BoolT)
                                                             [App (Test Equal (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 0x40000000000000w);
                                                                    App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFC00000000000w)]];
                                                                 Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                        Lit (Word8 4w)]];
                                                  App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 224w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (Arith Add (WordT W64))
                                                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                                                     [App (Arith And (WordT W64))
                                                                                        [App
                                                                                           (Arith (Shift Lsr)
                                                                                              (WordT W64))
                                                                                           [App
                                                                                              (FromTo IntT (WordT W64))
                                                                                              [Var (Short «v2»)];
                                                                                            Lit (Word64 1w)];
                                                                                         Lit (Word64 0xFFFFFw)];
                                                                                      Lit (Word64 44w)];
                                                                                   Lit (Word64 0xFFFFC00000000000w)];
                                                                                Lit (Word64 44w)]; Lit (Word64 44w)];
                                                                          Lit (Word64 0x700000000000w)];
                                                                       Lit (Word64 44w)]]]; Lit (Word8 0w)];
                                                           Lit (Word8 5w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 15w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 59w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0x1F00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]];
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 128w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [If
                                                             (App (Arith Not BoolT)
                                                                [App (Test Equal (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 0x8000000000000000w);
                                                                       App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)]];
                                                                    Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                           Lit (Word8 7w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 127w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 47w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFF00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]])))) -/
def riscv_enc_jumpcmp_equal_imm_v : v :=
  Closure (merge_env riscvProg_env_10 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709547524))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                Lit (Word64 (n2w 4095))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 147)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 111)),
                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 0))],
                                                  Lit (Word64 (n2w 15))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 4))],
                                              Lit (Word64 (n2w 255))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 128)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [If
                                            (App (ast.Arith ast.Not BoolT)
                                              [App (ast.Test ast.Equal (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 4611686018427387904)),
                                                        App (ast.Arith ast.Add (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (Word64 (n2w 1))],
                                                                    Lit (Word64 (n2w 4095))],
                                                                Lit (Word64 (n2w 52))],
                                                            Lit (Word64 (n2w 18437736874454810624))]],
                                                    Lit (Word64 (n2w 0))]])
                                            (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                          Lit (Word8 (n2w 7))]],
                                  Lit (Word8 (n2w 99))],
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 8))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))]],
                                      App (ast.Arith ast.And (WordT W8))
                                        [Lit (Word8 (n2w 15)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
                                                                                      Lit (Word64 (n2w 1))],
                                                                                  Lit (Word64 (n2w 4095))],
                                                                              Lit (Word64 (n2w 52))],
                                                                          Lit (Word64 (n2w 18437736874454810624))],
                                                                      Lit (Word64 (n2w 52))],
                                                                  Lit (Word64 (n2w 52))],
                                                              Lit (Word64 (n2w 1148417904979476480))],
                                                          Lit (Word64 (n2w 52))]]],
                                              Lit (Word8 (n2w 0))]]],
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 120))],
                                                  Lit (Word8 (n2w 3))]],
                                          Lit (Word8 (n2w 240))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 128)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [If
                                                        (App (ast.Arith ast.Not BoolT)
                                                          [App (ast.Test ast.Equal (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word64 (n2w 1))],
                                                                                Lit (Word64 (n2w 4095))],
                                                                            Lit (Word64 (n2w 52))],
                                                                        Lit (Word64 (n2w 18437736874454810624))]],
                                                                Lit (Word64 (n2w 0))]])
                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                      Lit (Word8 (n2w 7))]],
                                              App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 126)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2")))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 1))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w 4095))],
                                                                                              Lit (Word64 (n2w 52))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w
                                                                                                18437736874454810624))],
                                                                                      Lit (Word64 (n2w 56))],
                                                                                  Lit (Word64 (n2w 52))],
                                                                              Lit (Word64 (n2w 571957152676052992))],
                                                                          Lit (Word64 (n2w 52))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Lit (Word8 (n2w 1))]],
                                                  Lit (Word8 (n2w 1))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 147)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 111)),
                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 0))],
                                                  Lit (Word64 (n2w 15))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 4))],
                                              Lit (Word64 (n2w 255))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 99)),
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 8))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))]],
                                      Lit (Word8 (n2w 20))],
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 120))],
                                                  Lit (Word8 (n2w 3))]],
                                          Lit (Word8 (n2w 240))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 1)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 111)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 240)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2")))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 1))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w 1048575))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w
                                                                                                18446673704965373952))],
                                                                                      Lit (Word64 (n2w 55))],
                                                                                  Lit (Word64 (n2w 44))],
                                                                              Lit (Word64 (n2w 263882790666240))],
                                                                          Lit (Word64 (n2w 44))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Lit (Word8 (n2w 4))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith ast.Or (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [Lit (Word8 (n2w 16)),
                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [If
                                                                    (App (ast.Arith ast.Not BoolT)
                                                                      [App (ast.Test ast.Equal (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [Lit (Word64 (n2w 18014398509481984)),
                                                                                App (ast.Arith ast.Add (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith ast.And
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W64))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2")))],
                                                                                                Lit (Word64 (n2w 1))],
                                                                                            Lit (Word64 (n2w 1048575))],
                                                                                        Lit (Word64 (n2w 44))],
                                                                                    Lit
                                                                                      (Word64
                                                                                        (n2w 18446673704965373952))]],
                                                                            Lit (Word64 (n2w 0))]])
                                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                  Lit (Word8 (n2w 4))]],
                                                          App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 224)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [App (FromTo (WordT W64) IntT)
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith ast.Add
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
                                                                                                          (WordT W64))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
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
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v2")))],
                                                                                                                  Lit
                                                                                                                    (Word64
                                                                                                                      (n2w
                                                                                                                        1))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1048575))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                44))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w
                                                                                                            18446673704965373952))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 44))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w 123145302310912))],
                                                                                      Lit (Word64 (n2w 44))]]],
                                                                          Lit (Word8 (n2w 0))],
                                                                      Lit (Word8 (n2w 5))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 15)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 59))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64 (n2w 545357767376896))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 128)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [If
                                                                        (App (ast.Arith ast.Not BoolT)
                                                                          [App (ast.Test ast.Equal (WordT W64))
                                                                              [App (ast.Arith ast.And (WordT W64))
                                                                                  [Lit
                                                                                      (Word64
                                                                                        (n2w 9223372036854775808)),
                                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsr)
                                                                                                    (WordT W64))
                                                                                                  [App
                                                                                                      (FromTo IntT
                                                                                                        (WordT W64))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2")))],
                                                                                                    Lit
                                                                                                      (Word64 (n2w 1))],
                                                                                                Lit
                                                                                                  (Word64
                                                                                                    (n2w 1048575))],
                                                                                            Lit (Word64 (n2w 44))],
                                                                                        Lit
                                                                                          (Word64
                                                                                            (n2w
                                                                                              18446673704965373952))]],
                                                                                Lit (Word64 (n2w 0))]])
                                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                      Lit (Word8 (n2w 7))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 127)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 47))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 4486007441326080))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]))))

/- HOL4: riscvProg_env_11 = write «riscv_enc_jumpcmp_equal_imm» riscv_enc_jumpcmp_equal_imm_v riscvProg_env_10 -/
def riscvProg_env_11 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_equal_imm")) riscv_enc_jumpcmp_equal_imm_v riscvProg_env_10

/- HOL4: riscv_enc_jumpcmp_nottest_reg_v =
  Closure (merge_env riscvProg_env_11 (merge_env arm8Prog_env_71 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFF004w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                    Lit (Word64 4095w)]))
             (Con (SOME (Short «::»))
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 127w)];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 128w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [If
                                        (App (Arith Not BoolT)
                                           [App (Test Equal (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0x4000000000000000w);
                                                  App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 1w)]; Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                     Lit (Word64 0xFFE0000000000000w)]]; Lit (Word64 0w)]])
                                        (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 7w)]]; Lit (Word8 99w)];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 15w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]; Lit (Word64 0xFFE0000000000000w)];
                                                           Lit (Word64 52w)]; Lit (Word64 52w)];
                                                     Lit (Word64 0xFF0000000000000w)]; Lit (Word64 52w)]]];
                                         Lit (Word8 0w)]]; Lit (Word8 144w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 128w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [If
                                                 (App (Arith Not BoolT)
                                                    [App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x8000000000000000w);
                                                           App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]; Lit (Word64 0xFFE0000000000000w)]];
                                                        Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                               Lit (Word8 7w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 126w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                                       Lit (Word64 0xFFE0000000000000w)];
                                                                    Lit (Word64 56w)]; Lit (Word64 52w)];
                                                              Lit (Word64 0x7F0000000000000w)]; Lit (Word64 52w)]]];
                                                  Lit (Word8 0w)]; Lit (Word8 1w)]]]; Con (SOME (Short «[]»)) []]]]]]]]])
             (Con (SOME (Short «::»))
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 127w)];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                          Con (SOME (Short «::»))
                            [Lit (Word8 99w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 132w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 111w);
                                         Con (SOME (Short «::»))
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
                                                                      [App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)];
                                                                       Lit (Word64 55w)]; Lit (Word64 44w)];
                                                                 Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]];
                                                     Lit (Word8 0w)]; Lit (Word8 4w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 16w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [If
                                                          (App (Arith Not BoolT)
                                                             [App (Test Equal (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 0x40000000000000w);
                                                                    App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFC00000000000w)]];
                                                                 Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                        Lit (Word8 4w)]];
                                                  App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 224w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (Arith Add (WordT W64))
                                                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                                                     [App (Arith And (WordT W64))
                                                                                        [App
                                                                                           (Arith (Shift Lsr)
                                                                                              (WordT W64))
                                                                                           [App
                                                                                              (FromTo IntT (WordT W64))
                                                                                              [Var (Short «v2»)];
                                                                                            Lit (Word64 1w)];
                                                                                         Lit (Word64 0xFFFFFw)];
                                                                                      Lit (Word64 44w)];
                                                                                   Lit (Word64 0xFFFFC00000000000w)];
                                                                                Lit (Word64 44w)]; Lit (Word64 44w)];
                                                                          Lit (Word64 0x700000000000w)];
                                                                       Lit (Word64 44w)]]]; Lit (Word8 0w)];
                                                           Lit (Word8 5w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 15w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 59w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0x1F00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]];
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 128w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [If
                                                             (App (Arith Not BoolT)
                                                                [App (Test Equal (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 0x8000000000000000w);
                                                                       App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)]];
                                                                    Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                           Lit (Word8 7w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 127w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 47w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFF00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]])))) -/
def riscv_enc_jumpcmp_nottest_reg_v : v :=
  Closure (merge_env riscvProg_env_11 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709547524))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                Lit (Word64 (n2w 4095))]))
          (Con (some («namespace».Short (implode (lit "::"))))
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 127))],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 128)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [If
                                            (App (ast.Arith ast.Not BoolT)
                                              [App (ast.Test ast.Equal (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 4611686018427387904)),
                                                        App (ast.Arith ast.Add (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (Word64 (n2w 1))],
                                                                    Lit (Word64 (n2w 4095))],
                                                                Lit (Word64 (n2w 52))],
                                                            Lit (Word64 (n2w 18437736874454810624))]],
                                                    Lit (Word64 (n2w 0))]])
                                            (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                          Lit (Word8 (n2w 7))]],
                                  Lit (Word8 (n2w 99))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [Lit (Word8 (n2w 15)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
                                                                                      Lit (Word64 (n2w 1))],
                                                                                  Lit (Word64 (n2w 4095))],
                                                                              Lit (Word64 (n2w 52))],
                                                                          Lit (Word64 (n2w 18437736874454810624))],
                                                                      Lit (Word64 (n2w 52))],
                                                                  Lit (Word64 (n2w 52))],
                                                              Lit (Word64 (n2w 1148417904979476480))],
                                                          Lit (Word64 (n2w 52))]]],
                                              Lit (Word8 (n2w 0))]],
                                      Lit (Word8 (n2w 144))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 15)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 128)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [If
                                                        (App (ast.Arith ast.Not BoolT)
                                                          [App (ast.Test ast.Equal (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word64 (n2w 1))],
                                                                                Lit (Word64 (n2w 4095))],
                                                                            Lit (Word64 (n2w 52))],
                                                                        Lit (Word64 (n2w 18437736874454810624))]],
                                                                Lit (Word64 (n2w 0))]])
                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                      Lit (Word8 (n2w 7))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 126)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v2")))],
                                                                                                  Lit (Word64 (n2w 1))],
                                                                                              Lit (Word64 (n2w 4095))],
                                                                                          Lit (Word64 (n2w 52))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 18437736874454810624))],
                                                                                  Lit (Word64 (n2w 56))],
                                                                              Lit (Word64 (n2w 52))],
                                                                          Lit (Word64 (n2w 571957152676052992))],
                                                                      Lit (Word64 (n2w 52))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Lit (Word8 (n2w 1))]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 127))],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 99)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 132)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 15)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 111)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 240)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2")))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 1))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w 1048575))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w
                                                                                                18446673704965373952))],
                                                                                      Lit (Word64 (n2w 55))],
                                                                                  Lit (Word64 (n2w 44))],
                                                                              Lit (Word64 (n2w 263882790666240))],
                                                                          Lit (Word64 (n2w 44))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Lit (Word8 (n2w 4))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith ast.Or (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [Lit (Word8 (n2w 16)),
                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [If
                                                                    (App (ast.Arith ast.Not BoolT)
                                                                      [App (ast.Test ast.Equal (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [Lit (Word64 (n2w 18014398509481984)),
                                                                                App (ast.Arith ast.Add (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith ast.And
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W64))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2")))],
                                                                                                Lit (Word64 (n2w 1))],
                                                                                            Lit (Word64 (n2w 1048575))],
                                                                                        Lit (Word64 (n2w 44))],
                                                                                    Lit
                                                                                      (Word64
                                                                                        (n2w 18446673704965373952))]],
                                                                            Lit (Word64 (n2w 0))]])
                                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                  Lit (Word8 (n2w 4))]],
                                                          App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 224)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [App (FromTo (WordT W64) IntT)
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith ast.Add
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
                                                                                                          (WordT W64))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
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
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v2")))],
                                                                                                                  Lit
                                                                                                                    (Word64
                                                                                                                      (n2w
                                                                                                                        1))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1048575))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                44))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w
                                                                                                            18446673704965373952))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 44))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w 123145302310912))],
                                                                                      Lit (Word64 (n2w 44))]]],
                                                                          Lit (Word8 (n2w 0))],
                                                                      Lit (Word8 (n2w 5))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 15)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 59))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64 (n2w 545357767376896))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 128)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [If
                                                                        (App (ast.Arith ast.Not BoolT)
                                                                          [App (ast.Test ast.Equal (WordT W64))
                                                                              [App (ast.Arith ast.And (WordT W64))
                                                                                  [Lit
                                                                                      (Word64
                                                                                        (n2w 9223372036854775808)),
                                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsr)
                                                                                                    (WordT W64))
                                                                                                  [App
                                                                                                      (FromTo IntT
                                                                                                        (WordT W64))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2")))],
                                                                                                    Lit
                                                                                                      (Word64 (n2w 1))],
                                                                                                Lit
                                                                                                  (Word64
                                                                                                    (n2w 1048575))],
                                                                                            Lit (Word64 (n2w 44))],
                                                                                        Lit
                                                                                          (Word64
                                                                                            (n2w
                                                                                              18446673704965373952))]],
                                                                                Lit (Word64 (n2w 0))]])
                                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                      Lit (Word8 (n2w 7))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 127)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 47))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 4486007441326080))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]))))

/- HOL4: riscvProg_env_12 = write «riscv_enc_jumpcmp_nottest_reg» riscv_enc_jumpcmp_nottest_reg_v riscvProg_env_11 -/
def riscvProg_env_12 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_nottest_reg")) riscv_enc_jumpcmp_nottest_reg_v riscvProg_env_11

/- HOL4: riscv_enc_jumpcmp_notless_reg_v =
  Closure (merge_env riscvProg_env_12 (merge_env arm8Prog_env_71 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFF004w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                    Lit (Word64 4095w)]))
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [If
                            (App (Arith Not BoolT)
                               [App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x4000000000000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 1w)];
                                            Lit (Word64 4095w)]; Lit (Word64 52w)]]; Lit (Word64 0w)]]) (Lit (Word8 1w))
                            (Lit (Word8 0w)); Lit (Word8 7w)]]; Lit (Word8 99w)];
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]];
                       App (Arith Or (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 1w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]]; Lit (Word8 80w)]];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 128w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [If
                                     (App (Arith Not BoolT)
                                        [App (Test Equal (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0x8000000000000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 1w)]; Lit (Word64 4095w)]; Lit (Word64 52w)]];
                                            Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 7w)]];
                             App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 126w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 5w)]; Lit (Word64 127w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]; Lit (Word8 1w)]];
                                App (Arith And (WordT W8))
                                  [Lit (Word8 1w);
                                   App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                               Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]]]];
                          Con (SOME (Short «[]»)) []]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 99w);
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 68w)];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                          Con (SOME (Short «::»))
                            [Lit (Word8 111w);
                             Con (SOME (Short «::»))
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
                                                          [App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                                 Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)];
                                                           Lit (Word64 55w)]; Lit (Word64 44w)];
                                                     Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]]; Lit (Word8 0w)];
                                      Lit (Word8 4w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 16w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [If
                                              (App (Arith Not BoolT)
                                                 [App (Test Equal (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 0x40000000000000w);
                                                        App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                    Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                              Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)]];
                                                     Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                            Lit (Word8 4w)]];
                                      App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 224w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFE00000000000w)];
                                                                    Lit (Word64 44w)]; Lit (Word64 44w)];
                                                              Lit (Word64 0x700000000000w)]; Lit (Word64 44w)]]];
                                                  Lit (Word8 0w)]; Lit (Word8 5w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 15w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                          Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                    Lit (Word64 0xFFFFE00000000000w)]; Lit (Word64 59w)];
                                                              Lit (Word64 44w)]; Lit (Word64 0x1F00000000000w)];
                                                        Lit (Word64 44w)]]]; Lit (Word8 0w)]]]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 128w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [If
                                                 (App (Arith Not BoolT)
                                                    [App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x8000000000000000w);
                                                           App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                                 Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)]];
                                                        Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                               Lit (Word8 7w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 127w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                          Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                    Lit (Word64 0xFFFFE00000000000w)]; Lit (Word64 47w)];
                                                              Lit (Word64 44w)]; Lit (Word64 0xFF00000000000w)];
                                                        Lit (Word64 44w)]]]; Lit (Word8 0w)]]];
                                      Con (SOME (Short «[]»)) []]]]]]]]])))) -/
def riscv_enc_jumpcmp_notless_reg_v : v :=
  Closure (merge_env riscvProg_env_12 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709547524))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                Lit (Word64 (n2w 4095))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith ast.And (WordT W8))
                    [Lit (Word8 (n2w 128)),
                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [If
                            (App (ast.Arith ast.Not BoolT)
                              [App (ast.Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 4611686018427387904)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                    Lit (Word64 (n2w 1))],
                                                Lit (Word64 (n2w 4095))],
                                            Lit (Word64 (n2w 52))]],
                                    Lit (Word64 (n2w 0))]])
                            (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                          Lit (Word8 (n2w 7))]],
                  Lit (Word8 (n2w 99))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 15)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v2")))],
                                                      Lit (Word64 (n2w 1))],
                                                  Lit (Word64 (n2w 255))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))]],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 120))],
                                  Lit (Word8 (n2w 3))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 128)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [If
                                        (App (ast.Arith ast.Not BoolT)
                                          [App (ast.Test ast.Equal (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                                Lit (Word64 (n2w 1))],
                                                            Lit (Word64 (n2w 4095))],
                                                        Lit (Word64 (n2w 52))]],
                                                Lit (Word64 (n2w 0))]])
                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                      Lit (Word8 (n2w 7))]],
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 126)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 5))],
                                                              Lit (Word64 (n2w 127))],
                                                          Lit (Word64 (n2w 0))]]],
                                              Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 1))]],
                                  App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 1)),
                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 7))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 8))],
                                          Lit (Word8 (n2w 3))]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 99)),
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 68))],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 111)),
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
                                                                                      Lit (Word64 (n2w 1))],
                                                                                  Lit (Word64 (n2w 1048575))],
                                                                              Lit (Word64 (n2w 44))],
                                                                          Lit (Word64 (n2w 18446708889337462784))],
                                                                      Lit (Word64 (n2w 55))],
                                                                  Lit (Word64 (n2w 44))],
                                                              Lit (Word64 (n2w 263882790666240))],
                                                          Lit (Word64 (n2w 44))]]],
                                              Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 4))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 16)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [If
                                                    (App (ast.Arith ast.Not BoolT)
                                                      [App (ast.Test ast.Equal (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 18014398509481984)),
                                                                App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith ast.And (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 1))],
                                                                            Lit (Word64 (n2w 1048575))],
                                                                        Lit (Word64 (n2w 44))],
                                                                    Lit (Word64 (n2w 18446708889337462784))]],
                                                            Lit (Word64 (n2w 0))]])
                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                  Lit (Word8 (n2w 4))]],
                                          App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 224)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v2")))],
                                                                                                  Lit (Word64 (n2w 1))],
                                                                                              Lit
                                                                                                (Word64 (n2w 1048575))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 18446708889337462784))],
                                                                                  Lit (Word64 (n2w 44))],
                                                                              Lit (Word64 (n2w 44))],
                                                                          Lit (Word64 (n2w 123145302310912))],
                                                                      Lit (Word64 (n2w 44))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Lit (Word8 (n2w 5))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 15)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (FromTo IntT
                                                                                                  (WordT W64))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2")))],
                                                                                              Lit (Word64 (n2w 1))],
                                                                                          Lit (Word64 (n2w 1048575))],
                                                                                      Lit (Word64 (n2w 44))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446708889337462784))],
                                                                              Lit (Word64 (n2w 59))],
                                                                          Lit (Word64 (n2w 44))],
                                                                      Lit (Word64 (n2w 545357767376896))],
                                                                  Lit (Word64 (n2w 44))]]],
                                                      Lit (Word8 (n2w 0))]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 128)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [If
                                                        (App (ast.Arith ast.Not BoolT)
                                                          [App (ast.Test ast.Equal (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word64 (n2w 1))],
                                                                                Lit (Word64 (n2w 1048575))],
                                                                            Lit (Word64 (n2w 44))],
                                                                        Lit (Word64 (n2w 18446708889337462784))]],
                                                                Lit (Word64 (n2w 0))]])
                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                      Lit (Word8 (n2w 7))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 127)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (FromTo IntT
                                                                                                  (WordT W64))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2")))],
                                                                                              Lit (Word64 (n2w 1))],
                                                                                          Lit (Word64 (n2w 1048575))],
                                                                                      Lit (Word64 (n2w 44))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446708889337462784))],
                                                                              Lit (Word64 (n2w 47))],
                                                                          Lit (Word64 (n2w 44))],
                                                                      Lit (Word64 (n2w 4486007441326080))],
                                                                  Lit (Word64 (n2w 44))]]],
                                                      Lit (Word8 (n2w 0))]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))))

/- HOL4: riscvProg_env_13 = write «riscv_enc_jumpcmp_notless_reg» riscv_enc_jumpcmp_notless_reg_v riscvProg_env_12 -/
def riscvProg_env_13 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_notless_reg")) riscv_enc_jumpcmp_notless_reg_v riscvProg_env_12

/- HOL4: riscv_enc_jumpcmp_notlower_reg_v =
  Closure (merge_env riscvProg_env_13 (merge_env arm8Prog_env_71 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFF004w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                    Lit (Word64 4095w)]))
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [If
                            (App (Arith Not BoolT)
                               [App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x4000000000000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 1w)];
                                            Lit (Word64 4095w)]; Lit (Word64 52w)]]; Lit (Word64 0w)]]) (Lit (Word8 1w))
                            (Lit (Word8 0w)); Lit (Word8 7w)]]; Lit (Word8 99w)];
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]];
                       App (Arith Or (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 1w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]]; Lit (Word8 112w)]];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 128w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [If
                                     (App (Arith Not BoolT)
                                        [App (Test Equal (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0x8000000000000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 1w)]; Lit (Word64 4095w)]; Lit (Word64 52w)]];
                                            Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 7w)]];
                             App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 126w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 5w)]; Lit (Word64 127w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]; Lit (Word8 1w)]];
                                App (Arith And (WordT W8))
                                  [Lit (Word8 1w);
                                   App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                               Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]]]];
                          Con (SOME (Short «[]»)) []]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 99w);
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 100w)];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                          Con (SOME (Short «::»))
                            [Lit (Word8 111w);
                             Con (SOME (Short «::»))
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
                                                          [App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                                 Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)];
                                                           Lit (Word64 55w)]; Lit (Word64 44w)];
                                                     Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]]; Lit (Word8 0w)];
                                      Lit (Word8 4w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 16w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [If
                                              (App (Arith Not BoolT)
                                                 [App (Test Equal (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 0x40000000000000w);
                                                        App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                    Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                              Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)]];
                                                     Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                            Lit (Word8 4w)]];
                                      App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 224w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFE00000000000w)];
                                                                    Lit (Word64 44w)]; Lit (Word64 44w)];
                                                              Lit (Word64 0x700000000000w)]; Lit (Word64 44w)]]];
                                                  Lit (Word8 0w)]; Lit (Word8 5w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 15w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                          Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                    Lit (Word64 0xFFFFE00000000000w)]; Lit (Word64 59w)];
                                                              Lit (Word64 44w)]; Lit (Word64 0x1F00000000000w)];
                                                        Lit (Word64 44w)]]]; Lit (Word8 0w)]]]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 128w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [If
                                                 (App (Arith Not BoolT)
                                                    [App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x8000000000000000w);
                                                           App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                                 Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)]];
                                                        Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                               Lit (Word8 7w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 127w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                          Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                    Lit (Word64 0xFFFFE00000000000w)]; Lit (Word64 47w)];
                                                              Lit (Word64 44w)]; Lit (Word64 0xFF00000000000w)];
                                                        Lit (Word64 44w)]]]; Lit (Word8 0w)]]];
                                      Con (SOME (Short «[]»)) []]]]]]]]])))) -/
def riscv_enc_jumpcmp_notlower_reg_v : v :=
  Closure (merge_env riscvProg_env_13 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709547524))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                Lit (Word64 (n2w 4095))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith ast.And (WordT W8))
                    [Lit (Word8 (n2w 128)),
                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [If
                            (App (ast.Arith ast.Not BoolT)
                              [App (ast.Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 4611686018427387904)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                    Lit (Word64 (n2w 1))],
                                                Lit (Word64 (n2w 4095))],
                                            Lit (Word64 (n2w 52))]],
                                    Lit (Word64 (n2w 0))]])
                            (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                          Lit (Word8 (n2w 7))]],
                  Lit (Word8 (n2w 99))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 15)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v2")))],
                                                      Lit (Word64 (n2w 1))],
                                                  Lit (Word64 (n2w 255))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))]],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 120))],
                                  Lit (Word8 (n2w 3))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 128)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [If
                                        (App (ast.Arith ast.Not BoolT)
                                          [App (ast.Test ast.Equal (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                                Lit (Word64 (n2w 1))],
                                                            Lit (Word64 (n2w 4095))],
                                                        Lit (Word64 (n2w 52))]],
                                                Lit (Word64 (n2w 0))]])
                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                      Lit (Word8 (n2w 7))]],
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 126)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 5))],
                                                              Lit (Word64 (n2w 127))],
                                                          Lit (Word64 (n2w 0))]]],
                                              Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 1))]],
                                  App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 1)),
                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 7))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 8))],
                                          Lit (Word8 (n2w 3))]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 99)),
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 100))],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 111)),
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
                                                                                      Lit (Word64 (n2w 1))],
                                                                                  Lit (Word64 (n2w 1048575))],
                                                                              Lit (Word64 (n2w 44))],
                                                                          Lit (Word64 (n2w 18446708889337462784))],
                                                                      Lit (Word64 (n2w 55))],
                                                                  Lit (Word64 (n2w 44))],
                                                              Lit (Word64 (n2w 263882790666240))],
                                                          Lit (Word64 (n2w 44))]]],
                                              Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 4))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 16)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [If
                                                    (App (ast.Arith ast.Not BoolT)
                                                      [App (ast.Test ast.Equal (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 18014398509481984)),
                                                                App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith ast.And (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 1))],
                                                                            Lit (Word64 (n2w 1048575))],
                                                                        Lit (Word64 (n2w 44))],
                                                                    Lit (Word64 (n2w 18446708889337462784))]],
                                                            Lit (Word64 (n2w 0))]])
                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                  Lit (Word8 (n2w 4))]],
                                          App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 224)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v2")))],
                                                                                                  Lit (Word64 (n2w 1))],
                                                                                              Lit
                                                                                                (Word64 (n2w 1048575))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 18446708889337462784))],
                                                                                  Lit (Word64 (n2w 44))],
                                                                              Lit (Word64 (n2w 44))],
                                                                          Lit (Word64 (n2w 123145302310912))],
                                                                      Lit (Word64 (n2w 44))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Lit (Word8 (n2w 5))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 15)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (FromTo IntT
                                                                                                  (WordT W64))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2")))],
                                                                                              Lit (Word64 (n2w 1))],
                                                                                          Lit (Word64 (n2w 1048575))],
                                                                                      Lit (Word64 (n2w 44))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446708889337462784))],
                                                                              Lit (Word64 (n2w 59))],
                                                                          Lit (Word64 (n2w 44))],
                                                                      Lit (Word64 (n2w 545357767376896))],
                                                                  Lit (Word64 (n2w 44))]]],
                                                      Lit (Word8 (n2w 0))]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 128)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [If
                                                        (App (ast.Arith ast.Not BoolT)
                                                          [App (ast.Test ast.Equal (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word64 (n2w 1))],
                                                                                Lit (Word64 (n2w 1048575))],
                                                                            Lit (Word64 (n2w 44))],
                                                                        Lit (Word64 (n2w 18446708889337462784))]],
                                                                Lit (Word64 (n2w 0))]])
                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                      Lit (Word8 (n2w 7))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 127)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (FromTo IntT
                                                                                                  (WordT W64))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2")))],
                                                                                              Lit (Word64 (n2w 1))],
                                                                                          Lit (Word64 (n2w 1048575))],
                                                                                      Lit (Word64 (n2w 44))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446708889337462784))],
                                                                              Lit (Word64 (n2w 47))],
                                                                          Lit (Word64 (n2w 44))],
                                                                      Lit (Word64 (n2w 4486007441326080))],
                                                                  Lit (Word64 (n2w 44))]]],
                                                      Lit (Word8 (n2w 0))]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))))

/- HOL4: riscvProg_env_14 = write «riscv_enc_jumpcmp_notlower_reg» riscv_enc_jumpcmp_notlower_reg_v riscvProg_env_13 -/
def riscvProg_env_14 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_notlower_reg")) riscv_enc_jumpcmp_notlower_reg_v riscvProg_env_13

/- HOL4: riscv_enc_jumpcmp_notequal_reg_v =
  Closure (merge_env riscvProg_env_14 (merge_env arm8Prog_env_71 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFF004w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                    Lit (Word64 4095w)]))
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [If
                            (App (Arith Not BoolT)
                               [App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x4000000000000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 1w)];
                                            Lit (Word64 4095w)]; Lit (Word64 52w)]]; Lit (Word64 0w)]]) (Lit (Word8 1w))
                            (Lit (Word8 0w)); Lit (Word8 7w)]]; Lit (Word8 99w)];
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]];
                       App (Arith Or (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 1w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]]; Lit (Word8 16w)]];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 128w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [If
                                     (App (Arith Not BoolT)
                                        [App (Test Equal (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0x8000000000000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 1w)]; Lit (Word64 4095w)]; Lit (Word64 52w)]];
                                            Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 7w)]];
                             App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 126w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 5w)]; Lit (Word64 127w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]; Lit (Word8 1w)]];
                                App (Arith And (WordT W8))
                                  [Lit (Word8 1w);
                                   App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                               Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]]]];
                          Con (SOME (Short «[]»)) []]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 99w);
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 4w)];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                          Con (SOME (Short «::»))
                            [Lit (Word8 111w);
                             Con (SOME (Short «::»))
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
                                                          [App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                                 Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)];
                                                           Lit (Word64 55w)]; Lit (Word64 44w)];
                                                     Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]]; Lit (Word8 0w)];
                                      Lit (Word8 4w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 16w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [If
                                              (App (Arith Not BoolT)
                                                 [App (Test Equal (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 0x40000000000000w);
                                                        App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                    Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                              Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)]];
                                                     Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                            Lit (Word8 4w)]];
                                      App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 224w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFE00000000000w)];
                                                                    Lit (Word64 44w)]; Lit (Word64 44w)];
                                                              Lit (Word64 0x700000000000w)]; Lit (Word64 44w)]]];
                                                  Lit (Word8 0w)]; Lit (Word8 5w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 15w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                          Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                    Lit (Word64 0xFFFFE00000000000w)]; Lit (Word64 59w)];
                                                              Lit (Word64 44w)]; Lit (Word64 0x1F00000000000w)];
                                                        Lit (Word64 44w)]]]; Lit (Word8 0w)]]]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 128w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [If
                                                 (App (Arith Not BoolT)
                                                    [App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x8000000000000000w);
                                                           App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                                 Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)]];
                                                        Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                               Lit (Word8 7w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 127w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                          Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                    Lit (Word64 0xFFFFE00000000000w)]; Lit (Word64 47w)];
                                                              Lit (Word64 44w)]; Lit (Word64 0xFF00000000000w)];
                                                        Lit (Word64 44w)]]]; Lit (Word8 0w)]]];
                                      Con (SOME (Short «[]»)) []]]]]]]]])))) -/
def riscv_enc_jumpcmp_notequal_reg_v : v :=
  Closure (merge_env riscvProg_env_14 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709547524))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                Lit (Word64 (n2w 4095))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith ast.And (WordT W8))
                    [Lit (Word8 (n2w 128)),
                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [If
                            (App (ast.Arith ast.Not BoolT)
                              [App (ast.Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 4611686018427387904)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                    Lit (Word64 (n2w 1))],
                                                Lit (Word64 (n2w 4095))],
                                            Lit (Word64 (n2w 52))]],
                                    Lit (Word64 (n2w 0))]])
                            (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                          Lit (Word8 (n2w 7))]],
                  Lit (Word8 (n2w 99))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 15)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v2")))],
                                                      Lit (Word64 (n2w 1))],
                                                  Lit (Word64 (n2w 255))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))]],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 120))],
                                  Lit (Word8 (n2w 3))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 128)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [If
                                        (App (ast.Arith ast.Not BoolT)
                                          [App (ast.Test ast.Equal (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                                Lit (Word64 (n2w 1))],
                                                            Lit (Word64 (n2w 4095))],
                                                        Lit (Word64 (n2w 52))]],
                                                Lit (Word64 (n2w 0))]])
                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                      Lit (Word8 (n2w 7))]],
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 126)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 5))],
                                                              Lit (Word64 (n2w 127))],
                                                          Lit (Word64 (n2w 0))]]],
                                              Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 1))]],
                                  App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 1)),
                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 7))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 8))],
                                          Lit (Word8 (n2w 3))]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 99)),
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 4))],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 111)),
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
                                                                                      Lit (Word64 (n2w 1))],
                                                                                  Lit (Word64 (n2w 1048575))],
                                                                              Lit (Word64 (n2w 44))],
                                                                          Lit (Word64 (n2w 18446708889337462784))],
                                                                      Lit (Word64 (n2w 55))],
                                                                  Lit (Word64 (n2w 44))],
                                                              Lit (Word64 (n2w 263882790666240))],
                                                          Lit (Word64 (n2w 44))]]],
                                              Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 4))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 16)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [If
                                                    (App (ast.Arith ast.Not BoolT)
                                                      [App (ast.Test ast.Equal (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 18014398509481984)),
                                                                App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith ast.And (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 1))],
                                                                            Lit (Word64 (n2w 1048575))],
                                                                        Lit (Word64 (n2w 44))],
                                                                    Lit (Word64 (n2w 18446708889337462784))]],
                                                            Lit (Word64 (n2w 0))]])
                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                  Lit (Word8 (n2w 4))]],
                                          App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 224)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v2")))],
                                                                                                  Lit (Word64 (n2w 1))],
                                                                                              Lit
                                                                                                (Word64 (n2w 1048575))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 18446708889337462784))],
                                                                                  Lit (Word64 (n2w 44))],
                                                                              Lit (Word64 (n2w 44))],
                                                                          Lit (Word64 (n2w 123145302310912))],
                                                                      Lit (Word64 (n2w 44))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Lit (Word8 (n2w 5))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 15)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (FromTo IntT
                                                                                                  (WordT W64))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2")))],
                                                                                              Lit (Word64 (n2w 1))],
                                                                                          Lit (Word64 (n2w 1048575))],
                                                                                      Lit (Word64 (n2w 44))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446708889337462784))],
                                                                              Lit (Word64 (n2w 59))],
                                                                          Lit (Word64 (n2w 44))],
                                                                      Lit (Word64 (n2w 545357767376896))],
                                                                  Lit (Word64 (n2w 44))]]],
                                                      Lit (Word8 (n2w 0))]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 128)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [If
                                                        (App (ast.Arith ast.Not BoolT)
                                                          [App (ast.Test ast.Equal (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word64 (n2w 1))],
                                                                                Lit (Word64 (n2w 1048575))],
                                                                            Lit (Word64 (n2w 44))],
                                                                        Lit (Word64 (n2w 18446708889337462784))]],
                                                                Lit (Word64 (n2w 0))]])
                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                      Lit (Word8 (n2w 7))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 127)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (FromTo IntT
                                                                                                  (WordT W64))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2")))],
                                                                                              Lit (Word64 (n2w 1))],
                                                                                          Lit (Word64 (n2w 1048575))],
                                                                                      Lit (Word64 (n2w 44))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446708889337462784))],
                                                                              Lit (Word64 (n2w 47))],
                                                                          Lit (Word64 (n2w 44))],
                                                                      Lit (Word64 (n2w 4486007441326080))],
                                                                  Lit (Word64 (n2w 44))]]],
                                                      Lit (Word8 (n2w 0))]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))))

/- HOL4: riscvProg_env_15 = write «riscv_enc_jumpcmp_notequal_reg» riscv_enc_jumpcmp_notequal_reg_v riscvProg_env_14 -/
def riscvProg_env_15 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_notequal_reg")) riscv_enc_jumpcmp_notequal_reg_v riscvProg_env_14

/- HOL4: riscv_enc_jumpcmp_test_reg_v =
  Closure (merge_env riscvProg_env_15 (merge_env arm8Prog_env_71 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFF004w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                    Lit (Word64 4095w)]))
             (Con (SOME (Short «::»))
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 127w)];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 128w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [If
                                        (App (Arith Not BoolT)
                                           [App (Test Equal (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0x4000000000000000w);
                                                  App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 1w)]; Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                     Lit (Word64 0xFFE0000000000000w)]]; Lit (Word64 0w)]])
                                        (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 7w)]]; Lit (Word8 99w)];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 15w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]; Lit (Word64 0xFFE0000000000000w)];
                                                           Lit (Word64 52w)]; Lit (Word64 52w)];
                                                     Lit (Word64 0xFF0000000000000w)]; Lit (Word64 52w)]]];
                                         Lit (Word8 0w)]]; Lit (Word8 128w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 128w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [If
                                                 (App (Arith Not BoolT)
                                                    [App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x8000000000000000w);
                                                           App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]; Lit (Word64 0xFFE0000000000000w)]];
                                                        Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                               Lit (Word8 7w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 126w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 4095w)]; Lit (Word64 52w)];
                                                                       Lit (Word64 0xFFE0000000000000w)];
                                                                    Lit (Word64 56w)]; Lit (Word64 52w)];
                                                              Lit (Word64 0x7F0000000000000w)]; Lit (Word64 52w)]]];
                                                  Lit (Word8 0w)]; Lit (Word8 1w)]]]; Con (SOME (Short «[]»)) []]]]]]]]])
             (Con (SOME (Short «::»))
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 127w)];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                          Con (SOME (Short «::»))
                            [Lit (Word8 99w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 148w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 111w);
                                         Con (SOME (Short «::»))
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
                                                                      [App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)];
                                                                       Lit (Word64 55w)]; Lit (Word64 44w)];
                                                                 Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]];
                                                     Lit (Word8 0w)]; Lit (Word8 4w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 16w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [If
                                                          (App (Arith Not BoolT)
                                                             [App (Test Equal (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 0x40000000000000w);
                                                                    App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFC00000000000w)]];
                                                                 Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                        Lit (Word8 4w)]];
                                                  App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 224w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (Arith Add (WordT W64))
                                                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                                                     [App (Arith And (WordT W64))
                                                                                        [App
                                                                                           (Arith (Shift Lsr)
                                                                                              (WordT W64))
                                                                                           [App
                                                                                              (FromTo IntT (WordT W64))
                                                                                              [Var (Short «v2»)];
                                                                                            Lit (Word64 1w)];
                                                                                         Lit (Word64 0xFFFFFw)];
                                                                                      Lit (Word64 44w)];
                                                                                   Lit (Word64 0xFFFFC00000000000w)];
                                                                                Lit (Word64 44w)]; Lit (Word64 44w)];
                                                                          Lit (Word64 0x700000000000w)];
                                                                       Lit (Word64 44w)]]]; Lit (Word8 0w)];
                                                           Lit (Word8 5w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 15w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 59w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0x1F00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]];
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 128w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [If
                                                             (App (Arith Not BoolT)
                                                                [App (Test Equal (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 0x8000000000000000w);
                                                                       App (Arith Add (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v2»)];
                                                                                   Lit (Word64 1w)];
                                                                                Lit (Word64 0xFFFFFw)];
                                                                             Lit (Word64 44w)];
                                                                          Lit (Word64 0xFFFFC00000000000w)]];
                                                                    Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                                           Lit (Word8 7w)]];
                                                     App (Arith And (WordT W8))
                                                       [Lit (Word8 127w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word64 1w)];
                                                                                      Lit (Word64 0xFFFFFw)];
                                                                                   Lit (Word64 44w)];
                                                                                Lit (Word64 0xFFFFC00000000000w)];
                                                                             Lit (Word64 47w)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFF00000000000w)]; Lit (Word64 44w)]]];
                                                           Lit (Word8 0w)]]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]])))) -/
def riscv_enc_jumpcmp_test_reg_v : v :=
  Closure (merge_env riscvProg_env_15 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709547524))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                Lit (Word64 (n2w 4095))]))
          (Con (some («namespace».Short (implode (lit "::"))))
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 127))],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 128)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [If
                                            (App (ast.Arith ast.Not BoolT)
                                              [App (ast.Test ast.Equal (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 4611686018427387904)),
                                                        App (ast.Arith ast.Add (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (Word64 (n2w 1))],
                                                                    Lit (Word64 (n2w 4095))],
                                                                Lit (Word64 (n2w 52))],
                                                            Lit (Word64 (n2w 18437736874454810624))]],
                                                    Lit (Word64 (n2w 0))]])
                                            (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                          Lit (Word8 (n2w 7))]],
                                  Lit (Word8 (n2w 99))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [Lit (Word8 (n2w 15)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
                                                                                      Lit (Word64 (n2w 1))],
                                                                                  Lit (Word64 (n2w 4095))],
                                                                              Lit (Word64 (n2w 52))],
                                                                          Lit (Word64 (n2w 18437736874454810624))],
                                                                      Lit (Word64 (n2w 52))],
                                                                  Lit (Word64 (n2w 52))],
                                                              Lit (Word64 (n2w 1148417904979476480))],
                                                          Lit (Word64 (n2w 52))]]],
                                              Lit (Word8 (n2w 0))]],
                                      Lit (Word8 (n2w 128))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 15)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 128)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [If
                                                        (App (ast.Arith ast.Not BoolT)
                                                          [App (ast.Test ast.Equal (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word64 (n2w 1))],
                                                                                Lit (Word64 (n2w 4095))],
                                                                            Lit (Word64 (n2w 52))],
                                                                        Lit (Word64 (n2w 18437736874454810624))]],
                                                                Lit (Word64 (n2w 0))]])
                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                      Lit (Word8 (n2w 7))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 126)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v2")))],
                                                                                                  Lit (Word64 (n2w 1))],
                                                                                              Lit (Word64 (n2w 4095))],
                                                                                          Lit (Word64 (n2w 52))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 18437736874454810624))],
                                                                                  Lit (Word64 (n2w 56))],
                                                                              Lit (Word64 (n2w 52))],
                                                                          Lit (Word64 (n2w 571957152676052992))],
                                                                      Lit (Word64 (n2w 52))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Lit (Word8 (n2w 1))]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 127))],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 99)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 148)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 15)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 111)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 240)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2")))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 1))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w 1048575))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w
                                                                                                18446673704965373952))],
                                                                                      Lit (Word64 (n2w 55))],
                                                                                  Lit (Word64 (n2w 44))],
                                                                              Lit (Word64 (n2w 263882790666240))],
                                                                          Lit (Word64 (n2w 44))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Lit (Word8 (n2w 4))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith ast.Or (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [Lit (Word8 (n2w 16)),
                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [If
                                                                    (App (ast.Arith ast.Not BoolT)
                                                                      [App (ast.Test ast.Equal (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [Lit (Word64 (n2w 18014398509481984)),
                                                                                App (ast.Arith ast.Add (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith ast.And
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W64))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v2")))],
                                                                                                Lit (Word64 (n2w 1))],
                                                                                            Lit (Word64 (n2w 1048575))],
                                                                                        Lit (Word64 (n2w 44))],
                                                                                    Lit
                                                                                      (Word64
                                                                                        (n2w 18446673704965373952))]],
                                                                            Lit (Word64 (n2w 0))]])
                                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                  Lit (Word8 (n2w 4))]],
                                                          App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 224)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [App (FromTo (WordT W64) IntT)
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith ast.Add
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
                                                                                                          (WordT W64))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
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
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v2")))],
                                                                                                                  Lit
                                                                                                                    (Word64
                                                                                                                      (n2w
                                                                                                                        1))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1048575))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                44))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w
                                                                                                            18446673704965373952))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 44))],
                                                                                              Lit (Word64 (n2w 44))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w 123145302310912))],
                                                                                      Lit (Word64 (n2w 44))]]],
                                                                          Lit (Word8 (n2w 0))],
                                                                      Lit (Word8 (n2w 5))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 15)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 59))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64 (n2w 545357767376896))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 128)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [If
                                                                        (App (ast.Arith ast.Not BoolT)
                                                                          [App (ast.Test ast.Equal (WordT W64))
                                                                              [App (ast.Arith ast.And (WordT W64))
                                                                                  [Lit
                                                                                      (Word64
                                                                                        (n2w 9223372036854775808)),
                                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W64))
                                                                                          [App
                                                                                              (ast.Arith ast.And
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsr)
                                                                                                    (WordT W64))
                                                                                                  [App
                                                                                                      (FromTo IntT
                                                                                                        (WordT W64))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2")))],
                                                                                                    Lit
                                                                                                      (Word64 (n2w 1))],
                                                                                                Lit
                                                                                                  (Word64
                                                                                                    (n2w 1048575))],
                                                                                            Lit (Word64 (n2w 44))],
                                                                                        Lit
                                                                                          (Word64
                                                                                            (n2w
                                                                                              18446673704965373952))]],
                                                                                Lit (Word64 (n2w 0))]])
                                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                                      Lit (Word8 (n2w 7))]],
                                                              App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 127)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.And
                                                                                                          (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    1))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                1048575))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 44))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446673704965373952))],
                                                                                              Lit (Word64 (n2w 47))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 4486007441326080))],
                                                                                  Lit (Word64 (n2w 44))]]],
                                                                      Lit (Word8 (n2w 0))]]],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]))))

/- HOL4: riscvProg_env_16 = write «riscv_enc_jumpcmp_test_reg» riscv_enc_jumpcmp_test_reg_v riscvProg_env_15 -/
def riscvProg_env_16 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_test_reg")) riscv_enc_jumpcmp_test_reg_v riscvProg_env_15

/- HOL4: riscv_enc_jumpcmp_less_reg_v =
  Closure (merge_env riscvProg_env_16 (merge_env arm8Prog_env_71 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFF004w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                    Lit (Word64 4095w)]))
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 128w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [If
                            (App (Arith Not BoolT)
                               [App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x4000000000000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 1w)];
                                            Lit (Word64 4095w)]; Lit (Word64 52w)]]; Lit (Word64 0w)]]) (Lit (Word8 1w))
                            (Lit (Word8 0w)); Lit (Word8 7w)]]; Lit (Word8 99w)];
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]];
                       App (Arith Or (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 1w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]]; Lit (Word8 64w)]];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 128w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [If
                                     (App (Arith Not BoolT)
                                        [App (Test Equal (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0x8000000000000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 1w)]; Lit (Word64 4095w)]; Lit (Word64 52w)]];
                                            Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 7w)]];
                             App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 126w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 5w)]; Lit (Word64 127w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]; Lit (Word8 1w)]];
                                App (Arith And (WordT W8))
                                  [Lit (Word8 1w);
                                   App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                               Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]]]];
                          Con (SOME (Short «[]»)) []]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 99w);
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 84w)];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                            Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                                Lit (Word8 4w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 15w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
                       Con (SOME (Short «::»))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                          Con (SOME (Short «::»))
                            [Lit (Word8 111w);
                             Con (SOME (Short «::»))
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
                                                          [App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                                 Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)];
                                                           Lit (Word64 55w)]; Lit (Word64 44w)];
                                                     Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]]; Lit (Word8 0w)];
                                      Lit (Word8 4w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 16w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [If
                                              (App (Arith Not BoolT)
                                                 [App (Test Equal (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 0x40000000000000w);
                                                        App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                    Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                              Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)]];
                                                     Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                            Lit (Word8 4w)]];
                                      App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 224w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith Add (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                             Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFE00000000000w)];
                                                                    Lit (Word64 44w)]; Lit (Word64 44w)];
                                                              Lit (Word64 0x700000000000w)]; Lit (Word64 44w)]]];
                                                  Lit (Word8 0w)]; Lit (Word8 5w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 15w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                          Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                    Lit (Word64 0xFFFFE00000000000w)]; Lit (Word64 59w)];
                                                              Lit (Word64 44w)]; Lit (Word64 0x1F00000000000w)];
                                                        Lit (Word64 44w)]]]; Lit (Word8 0w)]]]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 128w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [If
                                                 (App (Arith Not BoolT)
                                                    [App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x8000000000000000w);
                                                           App (Arith Add (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                                       Lit (Word64 1w)]; Lit (Word64 0xFFFFFw)];
                                                                 Lit (Word64 44w)]; Lit (Word64 0xFFFFE00000000000w)]];
                                                        Lit (Word64 0w)]]) (Lit (Word8 1w)) (Lit (Word8 0w));
                                               Lit (Word8 7w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 127w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v2»)]; Lit (Word64 1w)];
                                                                          Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)];
                                                                    Lit (Word64 0xFFFFE00000000000w)]; Lit (Word64 47w)];
                                                              Lit (Word64 44w)]; Lit (Word64 0xFF00000000000w)];
                                                        Lit (Word64 44w)]]]; Lit (Word8 0w)]]];
                                      Con (SOME (Short «[]»)) []]]]]]]]])))) -/
def riscv_enc_jumpcmp_less_reg_v : v :=
  Closure (merge_env riscvProg_env_16 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709547524))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                Lit (Word64 (n2w 4095))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith ast.And (WordT W8))
                    [Lit (Word8 (n2w 128)),
                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [If
                            (App (ast.Arith ast.Not BoolT)
                              [App (ast.Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 4611686018427387904)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                    Lit (Word64 (n2w 1))],
                                                Lit (Word64 (n2w 4095))],
                                            Lit (Word64 (n2w 52))]],
                                    Lit (Word64 (n2w 0))]])
                            (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                          Lit (Word8 (n2w 7))]],
                  Lit (Word8 (n2w 99))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 15)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v2")))],
                                                      Lit (Word64 (n2w 1))],
                                                  Lit (Word64 (n2w 255))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))]],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 120))],
                                  Lit (Word8 (n2w 3))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 128)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [If
                                        (App (ast.Arith ast.Not BoolT)
                                          [App (ast.Test ast.Equal (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                                Lit (Word64 (n2w 1))],
                                                            Lit (Word64 (n2w 4095))],
                                                        Lit (Word64 (n2w 52))]],
                                                Lit (Word64 (n2w 0))]])
                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                      Lit (Word8 (n2w 7))]],
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 126)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 5))],
                                                              Lit (Word64 (n2w 127))],
                                                          Lit (Word64 (n2w 0))]]],
                                              Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 1))]],
                                  App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 1)),
                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 7))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 8))],
                                          Lit (Word8 (n2w 3))]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 99)),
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 84))],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 7))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 111)),
                              Con (some («namespace».Short (implode (lit "::"))))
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
                                                                                      Lit (Word64 (n2w 1))],
                                                                                  Lit (Word64 (n2w 1048575))],
                                                                              Lit (Word64 (n2w 44))],
                                                                          Lit (Word64 (n2w 18446708889337462784))],
                                                                      Lit (Word64 (n2w 55))],
                                                                  Lit (Word64 (n2w 44))],
                                                              Lit (Word64 (n2w 263882790666240))],
                                                          Lit (Word64 (n2w 44))]]],
                                              Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 4))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 16)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [If
                                                    (App (ast.Arith ast.Not BoolT)
                                                      [App (ast.Test ast.Equal (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 18014398509481984)),
                                                                App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith ast.And (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 1))],
                                                                            Lit (Word64 (n2w 1048575))],
                                                                        Lit (Word64 (n2w 44))],
                                                                    Lit (Word64 (n2w 18446708889337462784))]],
                                                            Lit (Word64 (n2w 0))]])
                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                  Lit (Word8 (n2w 4))]],
                                          App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 224)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v2")))],
                                                                                                  Lit (Word64 (n2w 1))],
                                                                                              Lit
                                                                                                (Word64 (n2w 1048575))],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 18446708889337462784))],
                                                                                  Lit (Word64 (n2w 44))],
                                                                              Lit (Word64 (n2w 44))],
                                                                          Lit (Word64 (n2w 123145302310912))],
                                                                      Lit (Word64 (n2w 44))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Lit (Word8 (n2w 5))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 15)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (FromTo IntT
                                                                                                  (WordT W64))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2")))],
                                                                                              Lit (Word64 (n2w 1))],
                                                                                          Lit (Word64 (n2w 1048575))],
                                                                                      Lit (Word64 (n2w 44))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446708889337462784))],
                                                                              Lit (Word64 (n2w 59))],
                                                                          Lit (Word64 (n2w 44))],
                                                                      Lit (Word64 (n2w 545357767376896))],
                                                                  Lit (Word64 (n2w 44))]]],
                                                      Lit (Word8 (n2w 0))]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 128)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [If
                                                        (App (ast.Arith ast.Not BoolT)
                                                          [App (ast.Test ast.Equal (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [Lit (Word64 (n2w 9223372036854775808)),
                                                                    App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word64 (n2w 1))],
                                                                                Lit (Word64 (n2w 1048575))],
                                                                            Lit (Word64 (n2w 44))],
                                                                        Lit (Word64 (n2w 18446708889337462784))]],
                                                                Lit (Word64 (n2w 0))]])
                                                        (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                                      Lit (Word8 (n2w 7))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 127)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (FromTo IntT
                                                                                                  (WordT W64))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2")))],
                                                                                              Lit (Word64 (n2w 1))],
                                                                                          Lit (Word64 (n2w 1048575))],
                                                                                      Lit (Word64 (n2w 44))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446708889337462784))],
                                                                              Lit (Word64 (n2w 47))],
                                                                          Lit (Word64 (n2w 44))],
                                                                      Lit (Word64 (n2w 4486007441326080))],
                                                                  Lit (Word64 (n2w 44))]]],
                                                      Lit (Word8 (n2w 0))]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))))

/- HOL4: riscvProg_env_17 = write «riscv_enc_jumpcmp_less_reg» riscv_enc_jumpcmp_less_reg_v riscvProg_env_16 -/
def riscvProg_env_17 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_less_reg")) riscv_enc_jumpcmp_less_reg_v riscvProg_env_16

end riscvProg
