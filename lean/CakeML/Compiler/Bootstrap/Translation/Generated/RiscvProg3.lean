import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg2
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

/- HOL4: riscv_enc_jumpcmp_lower_reg_v =
  Closure (merge_env riscvProg_env_17 (merge_env arm8Prog_env_71 init_env)) «v3»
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
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]]; Lit (Word8 96w)]];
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
                             Lit (Word8 7w)]]; Lit (Word8 116w)];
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
def riscv_enc_jumpcmp_lower_reg_v : v :=
  Closure (merge_env riscvProg_env_17 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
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
                      Lit (Word8 (n2w 116))],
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

/- HOL4: riscvProg_env_18 = write «riscv_enc_jumpcmp_lower_reg» riscv_enc_jumpcmp_lower_reg_v riscvProg_env_17 -/
def riscvProg_env_18 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_lower_reg")) riscv_enc_jumpcmp_lower_reg_v riscvProg_env_17

/- HOL4: riscv_enc_jumpcmp_equal_reg_v =
  Closure (merge_env riscvProg_env_18 (merge_env arm8Prog_env_71 init_env)) «v3»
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
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 1w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]]];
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
                             Lit (Word8 7w)]]; Lit (Word8 20w)];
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
def riscv_enc_jumpcmp_equal_reg_v : v :=
  Closure (merge_env riscvProg_env_18 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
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
                      App (ast.Arith ast.And (WordT W8))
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
                              Lit (Word8 (n2w 0))]]],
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
                      Lit (Word8 (n2w 20))],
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

/- HOL4: riscvProg_env_19 = write «riscv_enc_jumpcmp_equal_reg» riscv_enc_jumpcmp_equal_reg_v riscvProg_env_18 -/
def riscvProg_env_19 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_equal_reg")) riscv_enc_jumpcmp_equal_reg_v riscvProg_env_18

/- HOL4: riscv_enc_jump_v =
  Closure (merge_env riscvProg_env_19 (merge_env arm8Prog_env_71 init_env)) «v1»
    (If
       (Log Andalso
          (App Opapp
             [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFF00000w)];
              App (FromTo IntT (WordT W64)) [Var (Short «v1»)]])
          (App Opapp
             [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
              Lit (Word64 0xFFFFFw)]))
       (Con (SOME (Short «::»))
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
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 12w)];
                                   Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 224w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 1w)];
                                         Lit (Word64 7w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 5w)]];
                    App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 16w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 11w)];
                                            Lit (Word64 1w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 15w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 16w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]]]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 128w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 20w)];
                                            Lit (Word64 1w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 7w)]];
                       App (Arith And (WordT W8))
                         [Lit (Word8 127w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]]];
                    Con (SOME (Short «[]»)) []]]]])
       (Con (SOME (Short «::»))
          [Lit (Word8 151w);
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
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                            App (FromTo IntT (WordT W64))
                                              [App (Arith Mul IntT)
                                                 [Lit (IntLit 18446744073709551615);
                                                  App (FromTo (WordT W64) IntT)
                                                    [App (Arith Or (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 4095w);
                                                           App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
                                                        If
                                                          (App (Test Equal (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 0x10000000000000w);
                                                                 App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 11w)];
                                                                       Lit (Word64 4095w)]; Lit (Word64 52w)]];
                                                              Lit (Word64 0x10000000000000w)])
                                                          (Lit (Word64 0xFFFFFFFFFFFFF000w)) (Lit (Word64 0w))]]]]];
                                         Lit (Word64 12w)]; Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Lit (Word8 4w)]]; Lit (Word8 15w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                      App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 18446744073709551615);
                                            App (FromTo (WordT W64) IntT)
                                              [App (Arith Or (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 4095w);
                                                     App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
                                                  If
                                                    (App (Test Equal (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x10000000000000w);
                                                           App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 11w)]; Lit (Word64 4095w)];
                                                              Lit (Word64 52w)]]; Lit (Word64 0x10000000000000w)])
                                                    (Lit (Word64 0xFFFFFFFFFFFFF000w)) (Lit (Word64 0w))]]]]];
                                   Lit (Word64 16w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                         App (FromTo IntT (WordT W64))
                                           [App (Arith Mul IntT)
                                              [Lit (IntLit 18446744073709551615);
                                               App (FromTo (WordT W64) IntT)
                                                 [App (Arith Or (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 4095w);
                                                        App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
                                                     If
                                                       (App (Test Equal (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [Lit (Word64 0x10000000000000w);
                                                              App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                       Lit (Word64 11w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]]; Lit (Word64 0x10000000000000w)])
                                                       (Lit (Word64 0xFFFFFFFFFFFFF000w)) (Lit (Word64 0w))]]]]];
                                      Lit (Word64 24w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 103w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 128w);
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
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 0w)]; Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]; Lit (Word8 4w)]]; Lit (Word8 15w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                               Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «[]»)) []]]]]]]]])) -/
def riscv_enc_jump_v : v :=
  Closure (merge_env riscvProg_env_19 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (If
      (Log Andalso
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                Lit (Word64 (n2w 18446744073708503040))],
            App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]])
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]],
            Lit (Word64 (n2w 1048575))]))
      (Con (some («namespace».Short (implode (lit "::"))))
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
                                              Lit (Word64 (n2w 12))],
                                          Lit (Word64 (n2w 15))],
                                      Lit (Word64 (n2w 0))]]],
                          Lit (Word8 (n2w 0))],
                      Lit (Word8 (n2w 4))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [Lit (Word8 (n2w 224)),
                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 1))],
                                                  Lit (Word64 (n2w 7))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 5))]],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word64 (n2w 11))],
                                                      Lit (Word64 (n2w 1))],
                                                  Lit (Word64 (n2w 0))]]],
                                      Lit (Word8 (n2w 0))],
                                  Lit (Word8 (n2w 4))]],
                          App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 15)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 16))],
                                                  Lit (Word64 (n2w 255))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 128)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word64 (n2w 20))],
                                                      Lit (Word64 (n2w 1))],
                                                  Lit (Word64 (n2w 0))]]],
                                      Lit (Word8 (n2w 0))],
                                  Lit (Word8 (n2w 7))]],
                          App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 127)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                  Lit (Word8 (n2w 0))]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 151)),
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
                                                [App (ast.Arith ast.Add (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      App (FromTo IntT (WordT W64))
                                                        [App (ast.Arith ast.Mul IntT)
                                                            [Lit (IntLit (int_of_num 18446744073709551615)),
                                                              App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [Lit (Word64 (n2w 4095)),
                                                                          App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))]],
                                                                      If
                                                                        (App (ast.Test ast.Equal (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [Lit (Word64 (n2w 4503599627370496)),
                                                                                App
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
                                                                                                      (lit "v1")))],
                                                                                            Lit (Word64 (n2w 11))],
                                                                                        Lit (Word64 (n2w 4095))],
                                                                                    Lit (Word64 (n2w 52))]],
                                                                            Lit (Word64 (n2w 4503599627370496))])
                                                                        (Lit (Word64 (n2w 18446744073709547520)))
                                                                        (Lit (Word64 (n2w 0)))]]]]],
                                                  Lit (Word64 (n2w 12))],
                                              Lit (Word64 (n2w 15))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Lit (Word8 (n2w 4))]],
                  Lit (Word8 (n2w 15))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.Add (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              App (FromTo IntT (WordT W64))
                                                [App (ast.Arith ast.Mul IntT)
                                                    [Lit (IntLit (int_of_num 18446744073709551615)),
                                                      App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith ast.And (WordT W64))
                                                                [Lit (Word64 (n2w 4095)),
                                                                  App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v1")))]],
                                                              If
                                                                (App (ast.Test ast.Equal (WordT W64))
                                                                  [App (ast.Arith ast.And (WordT W64))
                                                                      [Lit (Word64 (n2w 4503599627370496)),
                                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v1")))],
                                                                                    Lit (Word64 (n2w 11))],
                                                                                Lit (Word64 (n2w 4095))],
                                                                            Lit (Word64 (n2w 52))]],
                                                                    Lit (Word64 (n2w 4503599627370496))])
                                                                (Lit (Word64 (n2w 18446744073709547520)))
                                                                (Lit (Word64 (n2w 0)))]]]]],
                                          Lit (Word64 (n2w 16))],
                                      Lit (Word64 (n2w 255))],
                                  Lit (Word64 (n2w 0))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  App (FromTo IntT (WordT W64))
                                                    [App (ast.Arith ast.Mul IntT)
                                                        [Lit (IntLit (int_of_num 18446744073709551615)),
                                                          App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [Lit (Word64 (n2w 4095)),
                                                                      App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v1")))]],
                                                                  If
                                                                    (App (ast.Test ast.Equal (WordT W64))
                                                                      [App (ast.Arith ast.And (WordT W64))
                                                                          [Lit (Word64 (n2w 4503599627370496)),
                                                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App (ast.Arith ast.And (WordT W64))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W64))
                                                                                      [App (FromTo IntT (WordT W64))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v1")))],
                                                                                        Lit (Word64 (n2w 11))],
                                                                                    Lit (Word64 (n2w 4095))],
                                                                                Lit (Word64 (n2w 52))]],
                                                                        Lit (Word64 (n2w 4503599627370496))])
                                                                    (Lit (Word64 (n2w 18446744073709547520)))
                                                                    (Lit (Word64 (n2w 0)))]]]]],
                                              Lit (Word64 (n2w 24))],
                                          Lit (Word64 (n2w 255))],
                                      Lit (Word64 (n2w 0))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 103)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 128)),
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v1")))],
                                                                      Lit (Word64 (n2w 0))],
                                                                  Lit (Word64 (n2w 15))],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Lit (Word8 (n2w 4))]],
                                      Lit (Word8 (n2w 15))],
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
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))

/- HOL4: riscvProg_env_20 = write «riscv_enc_jump» riscv_enc_jump_v riscvProg_env_19 -/
def riscvProg_env_20 : sem_env v := write (implode (lit "riscv_enc_jump")) riscv_enc_jump_v riscvProg_env_19

/- HOL4: riscv_enc_jumpreg_v =
  Closure (merge_env riscvProg_env_20 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Con (SOME (Short «::»))
       [Lit (Word8 103w);
        Con (SOME (Short «::»))
          [App (Arith And (WordT W8))
             [Lit (Word8 128w);
              App (Arith (Shift Lsl) (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                          Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
           Con (SOME (Short «::»))
             [App (Arith And (WordT W8))
                [Lit (Word8 15w);
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                          Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
              Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]) -/
def riscv_enc_jumpreg_v : v :=
  Closure (merge_env riscvProg_env_20 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [Lit (Word8 (n2w 103)),
        Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.And (WordT W8))
              [Lit (Word8 (n2w 128)),
                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 8))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 7))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 15)),
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 120))],
                        Lit (Word8 (n2w 3))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])

/- HOL4: riscvProg_env_21 = write «riscv_enc_jumpreg» riscv_enc_jumpreg_v riscvProg_env_20 -/
def riscvProg_env_21 : sem_env v :=
  write (implode (lit "riscv_enc_jumpreg")) riscv_enc_jumpreg_v riscvProg_env_20

/- HOL4: riscv_enc_mem_store_v =
  Closure (merge_env riscvProg_env_21 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                   Lit (Word64 1w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 7w)];
                 Lit (Word8 35w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 1w)];
                                      Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 48w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                          Lit (Word8 4w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 5w)];
                                            Lit (Word64 127w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 1w)];
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_mem_store_v : v :=
  Closure (merge_env riscvProg_env_21 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v3")))],
                                            Lit (Word64 (n2w 0))],
                                        Lit (Word64 (n2w 1))],
                                    Lit (Word64 (n2w 0))]]],
                        Lit (Word8 (n2w 0))],
                    Lit (Word8 (n2w 7))],
                Lit (Word8 (n2w 35))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                        Lit (Word8 (n2w 7))],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 1))],
                                            Lit (Word64 (n2w 15))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Lit (Word8 (n2w 48))]],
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
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 4))],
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
                            Lit (Word8 (n2w 3))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 5))],
                                                    Lit (Word64 (n2w 127))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 1))],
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
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_22 = write «riscv_enc_mem_store» riscv_enc_mem_store_v riscvProg_env_21 -/
def riscvProg_env_22 : sem_env v :=
  write (implode (lit "riscv_enc_mem_store")) riscv_enc_mem_store_v riscvProg_env_21

/- HOL4: riscv_enc_mem_store8_v =
  Closure (merge_env riscvProg_env_22 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                   Lit (Word64 1w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 7w)];
                 Lit (Word8 35w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 1w)];
                                   Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                          Lit (Word8 4w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 5w)];
                                            Lit (Word64 127w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 1w)];
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_mem_store8_v : v :=
  Closure (merge_env riscvProg_env_22 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v3")))],
                                            Lit (Word64 (n2w 0))],
                                        Lit (Word64 (n2w 1))],
                                    Lit (Word64 (n2w 0))]]],
                        Lit (Word8 (n2w 0))],
                    Lit (Word8 (n2w 7))],
                Lit (Word8 (n2w 35))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                        Lit (Word8 (n2w 7))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v3")))],
                                            Lit (Word64 (n2w 1))],
                                        Lit (Word64 (n2w 15))],
                                    Lit (Word64 (n2w 0))]]],
                        Lit (Word8 (n2w 0))]],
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
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 4))],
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
                            Lit (Word8 (n2w 3))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 5))],
                                                    Lit (Word64 (n2w 127))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 1))],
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
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_23 = write «riscv_enc_mem_store8» riscv_enc_mem_store8_v riscvProg_env_22 -/
def riscvProg_env_23 : sem_env v :=
  write (implode (lit "riscv_enc_mem_store8")) riscv_enc_mem_store8_v riscvProg_env_22

/- HOL4: riscv_enc_mem_store16_v =
  Closure (merge_env riscvProg_env_23 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                   Lit (Word64 1w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 7w)];
                 Lit (Word8 35w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 1w)];
                                      Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 16w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                          Lit (Word8 4w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 5w)];
                                            Lit (Word64 127w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 1w)];
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_mem_store16_v : v :=
  Closure (merge_env riscvProg_env_23 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v3")))],
                                            Lit (Word64 (n2w 0))],
                                        Lit (Word64 (n2w 1))],
                                    Lit (Word64 (n2w 0))]]],
                        Lit (Word8 (n2w 0))],
                    Lit (Word8 (n2w 7))],
                Lit (Word8 (n2w 35))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                        Lit (Word8 (n2w 7))],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 1))],
                                            Lit (Word64 (n2w 15))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Lit (Word8 (n2w 16))]],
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
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 4))],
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
                            Lit (Word8 (n2w 3))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 5))],
                                                    Lit (Word64 (n2w 127))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 1))],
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
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_24 = write «riscv_enc_mem_store16» riscv_enc_mem_store16_v riscvProg_env_23 -/
def riscvProg_env_24 : sem_env v :=
  write (implode (lit "riscv_enc_mem_store16")) riscv_enc_mem_store16_v riscvProg_env_23

/- HOL4: riscv_enc_mem_store32_v =
  Closure (merge_env riscvProg_env_24 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                   Lit (Word64 1w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 7w)];
                 Lit (Word8 35w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 1w)];
                                      Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 32w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                          Lit (Word8 4w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 5w)];
                                            Lit (Word64 127w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 1w)];
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_mem_store32_v : v :=
  Closure (merge_env riscvProg_env_24 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v3")))],
                                            Lit (Word64 (n2w 0))],
                                        Lit (Word64 (n2w 1))],
                                    Lit (Word64 (n2w 0))]]],
                        Lit (Word8 (n2w 0))],
                    Lit (Word8 (n2w 7))],
                Lit (Word8 (n2w 35))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                        Lit (Word8 (n2w 7))],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 1))],
                                            Lit (Word64 (n2w 15))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Lit (Word8 (n2w 32))]],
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
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 4))],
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
                            Lit (Word8 (n2w 3))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 5))],
                                                    Lit (Word64 (n2w 127))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 1))],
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
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_25 = write «riscv_enc_mem_store32» riscv_enc_mem_store32_v riscvProg_env_24 -/
def riscvProg_env_25 : sem_env v :=
  write (implode (lit "riscv_enc_mem_store32")) riscv_enc_mem_store32_v riscvProg_env_24

/- HOL4: riscv_enc_mem_load_v =
  Closure (merge_env riscvProg_env_25 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 48w)]];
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
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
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
def riscv_enc_mem_load_v : v :=
  Closure (merge_env riscvProg_env_25 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 8))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 7))],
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
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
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
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 120))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 48))]],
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
                            Lit (Word8 (n2w 3))]],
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

/- HOL4: riscvProg_env_26 = write «riscv_enc_mem_load» riscv_enc_mem_load_v riscvProg_env_25 -/
def riscvProg_env_26 : sem_env v :=
  write (implode (lit "riscv_enc_mem_load")) riscv_enc_mem_load_v riscvProg_env_25

/- HOL4: riscv_enc_mem_load8_v =
  Closure (merge_env riscvProg_env_26 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 64w)]];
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
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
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
def riscv_enc_mem_load8_v : v :=
  Closure (merge_env riscvProg_env_26 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 8))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 7))],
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
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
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
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 120))],
                            Lit (Word8 (n2w 3))],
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
                            Lit (Word8 (n2w 3))]],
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

/- HOL4: riscvProg_env_27 = write «riscv_enc_mem_load8» riscv_enc_mem_load8_v riscvProg_env_26 -/
def riscvProg_env_27 : sem_env v :=
  write (implode (lit "riscv_enc_mem_load8")) riscv_enc_mem_load8_v riscvProg_env_26

/- HOL4: riscv_enc_mem_load16_v =
  Closure (merge_env riscvProg_env_27 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 80w)]];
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
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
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
def riscv_enc_mem_load16_v : v :=
  Closure (merge_env riscvProg_env_27 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 8))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 7))],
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
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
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
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 120))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 80))]],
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
                            Lit (Word8 (n2w 3))]],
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

/- HOL4: riscvProg_env_28 = write «riscv_enc_mem_load16» riscv_enc_mem_load16_v riscvProg_env_27 -/
def riscvProg_env_28 : sem_env v :=
  write (implode (lit "riscv_enc_mem_load16")) riscv_enc_mem_load16_v riscvProg_env_27

/- HOL4: riscv_enc_mem_load32_v =
  Closure (merge_env riscvProg_env_28 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 96w)]];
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
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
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
def riscv_enc_mem_load32_v : v :=
  Closure (merge_env riscvProg_env_28 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 8))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 7))],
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
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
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
                                              [Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 120))],
                            Lit (Word8 (n2w 3))],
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
                            Lit (Word8 (n2w 3))]],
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

/- HOL4: riscvProg_env_29 = write «riscv_enc_mem_load32» riscv_enc_mem_load32_v riscvProg_env_28 -/
def riscvProg_env_29 : sem_env v :=
  write (implode (lit "riscv_enc_mem_load32")) riscv_enc_mem_load32_v riscvProg_env_28

/- HOL4: riscv_enc_arith_suboverflow_v =
  Closure (merge_env riscvProg_env_29 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 79w)];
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]]; Lit (Word8 51w)];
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                                  Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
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
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                           Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                  Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 4w)]];
                                      App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 1w);
                                            App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                           Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
                                                  Lit (Word8 8w)]; Lit (Word8 3w)]]; Lit (Word8 64w)];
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
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
                                               App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 15w);
                                                     App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                           Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 64w)]];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                              Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 4w)]];
                                                  App (Arith And (WordT W8))
                                                    [Lit (Word8 15w);
                                                     App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                           Lit (Word8 120w)]; Lit (Word8 3w)]]];
                                               Con (SOME (Short «::»))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 1w);
                                                     App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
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
                                                                               [Var (Short «v4»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
                                                        Lit (Word8 19w)];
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
                                                                                  [Var (Short «v4»)]; Lit (Word8 3w)];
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
                                                                                  [Var (Short «v4»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 120w)]; Lit (Word8 3w)]];
                                                              Lit (Word8 64w)]];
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
                                                                                  [Var (Short «v4»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 120w)]; Lit (Word8 3w)]];
                                                              Lit (Word8 240w)];
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 255w);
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
                                                                                           [Var (Short «v4»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 8w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 7w)]]; Lit (Word8 51w)];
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
                                                                                           [Var (Short «v4»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 120w)]; Lit (Word8 3w)]];
                                                                       Lit (Word8 240w)];
                                                                    Con (SOME (Short «::»))
                                                                      [App (Arith Or (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [Lit (Word8 240w);
                                                                             App (Arith (Shift Lsl) (WordT W8))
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
                                                                                      Lit (Word8 120w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 4w)]]; Lit (Word8 15w)];
                                                                       Con (SOME (Short «::»))
                                                                         [App (Arith And (WordT W8))
                                                                            [Lit (Word8 1w);
                                                                             App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (Arith (Shift Lsr) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v4»)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 7w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 8w)];
                                                                                Lit (Word8 3w)]];
                                                                          Con (SOME (Short «::»))
                                                                            [App (Arith Or (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [Lit (Word8 128w);
                                                                                   App (Arith (Shift Lsl) (WordT W8))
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
                                                                                            Lit (Word8 8w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 7w)]]; Lit (Word8 19w)];
                                                                             Con (SOME (Short «::»))
                                                                               [App (Arith Or (WordT W8))
                                                                                  [App (Arith And (WordT W8))
                                                                                     [Lit (Word8 128w);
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
                                                                                               Lit (Word8 8w)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 7w)]];
                                                                                   App (Arith Or (WordT W8))
                                                                                     [App (Arith And (WordT W8))
                                                                                        [Lit (Word8 15w);
                                                                                         App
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
                                                                                                     Lit (Word8 4w)];
                                                                                                  Lit (Word8 3w)];
                                                                                               Lit (Word8 120w)];
                                                                                            Lit (Word8 3w)]];
                                                                                      Lit (Word8 80w)]];
                                                                                Con (SOME (Short «::»))
                                                                                  [App (Arith Or (WordT W8))
                                                                                     [App (Arith And (WordT W8))
                                                                                        [Lit (Word8 15w);
                                                                                         App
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
                                                                                                     Lit (Word8 4w)];
                                                                                                  Lit (Word8 3w)];
                                                                                               Lit (Word8 120w)];
                                                                                            Lit (Word8 3w)]];
                                                                                      Lit (Word8 240w)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Word8 3w);
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]])))) -/
def riscv_enc_arith_suboverflow_v : v :=
  Closure (merge_env riscvProg_env_29 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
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
                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 79))],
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 7))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 8))],
                                                      Lit (Word8 (n2w 3))]],
                                              Lit (Word8 (n2w 64))],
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
                                                                                      (implode (lit "v4")))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v3")))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4")))],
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
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v3")))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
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
                                                                                                              "v4")))],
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
                                                                                                              "v4")))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 4))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 120))],
                                                                                  Lit (Word8 (n2w 3))]],
                                                                          Lit (Word8 (n2w 64))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App (ast.Arith ast.Or (WordT W8))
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
                                                                                                              "v4")))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 4))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 120))],
                                                                                  Lit (Word8 (n2w 3))]],
                                                                          Lit (Word8 (n2w 240))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 255)),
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
                                                                                                                          "v4")))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 4))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8 (n2w 120))],
                                                                                              Lit (Word8 (n2w 3))]],
                                                                                      Lit (Word8 (n2w 240))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [App (ast.Arith ast.Or (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W8))
                                                                                            [Lit (Word8 (n2w 240)),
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
                                                                                                                120))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 4))]],
                                                                                          Lit (Word8 (n2w 15))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W8))
                                                                                            [Lit (Word8 (n2w 1)),
                                                                                              App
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
                                                                                                                              "v4")))],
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
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 8))],
                                                                                                  Lit (Word8 (n2w 3))]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [App
                                                                                                (ast.Arith ast.Or
                                                                                                  (WordT W8))
                                                                                                [App
                                                                                                    (ast.Arith ast.And
                                                                                                      (WordT W8))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 128)),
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
                                                                                                                        8))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                7))]],
                                                                                                  Lit (Word8 (n2w 19))],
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
                                                                                                                128)),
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
                                                                                                                            8))],
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        3))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    7))]],
                                                                                                      App
                                                                                                        (ast.Arith
                                                                                                          ast.Or
                                                                                                          (WordT W8))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    15)),
                                                                                                              App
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
                                                                                                                      (n2w
                                                                                                                        3))]],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                80))]],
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
                                                                                                              ast.And
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    15)),
                                                                                                              App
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
                                                                                                                      (n2w
                                                                                                                        3))]],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                240))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w 3)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]))))

/- HOL4: riscvProg_env_30 = write «riscv_enc_arith_suboverflow» riscv_enc_arith_suboverflow_v riscvProg_env_29 -/
def riscvProg_env_30 : sem_env v :=
  write (implode (lit "riscv_enc_arith_suboverflow")) riscv_enc_arith_suboverflow_v riscvProg_env_29

/- HOL4: riscv_enc_arith_addoverflow_v =
  Closure (merge_env riscvProg_env_30 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 79w)];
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
                          Con (SOME (Short «::»))
                            [Lit (Word8 147w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 207w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 255w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 255w);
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
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
                                               App (Arith And (WordT W8))
                                                 [Lit (Word8 15w);
                                                  App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                        Lit (Word8 120w)]; Lit (Word8 3w)]]];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                              Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 4w)]];
                                                  App (Arith And (WordT W8))
                                                    [Lit (Word8 15w);
                                                     App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                           Lit (Word8 120w)]; Lit (Word8 3w)]]];
                                               Con (SOME (Short «::»))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 1w);
                                                     App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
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
                                                                               [Var (Short «v4»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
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
                                                                                  [Var (Short «v3»)]; Lit (Word8 3w)];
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
                                                                                  [Var (Short «v4»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 120w)]; Lit (Word8 3w)]];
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
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v1»)]; Lit (Word8 3w)];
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
                                                                                  [Var (Short «v3»)]; Lit (Word8 3w)];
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
                                                                                  [Var (Short «v1»)]; Lit (Word8 3w)];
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
                                                                                           [Var (Short «v4»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 8w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 7w)]]; Lit (Word8 51w)];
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
                                                                                           [Var (Short «v4»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 120w)]; Lit (Word8 3w)]];
                                                                       Lit (Word8 240w)];
                                                                    Con (SOME (Short «::»))
                                                                      [App (Arith Or (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [Lit (Word8 240w);
                                                                             App (Arith (Shift Lsl) (WordT W8))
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
                                                                                      Lit (Word8 120w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 4w)]]; Lit (Word8 15w)];
                                                                       Con (SOME (Short «::»))
                                                                         [App (Arith And (WordT W8))
                                                                            [Lit (Word8 1w);
                                                                             App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (Arith (Shift Lsr) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v4»)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 7w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 8w)];
                                                                                Lit (Word8 3w)]];
                                                                          Con (SOME (Short «::»))
                                                                            [App (Arith Or (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [Lit (Word8 128w);
                                                                                   App (Arith (Shift Lsl) (WordT W8))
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
                                                                                            Lit (Word8 8w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 7w)]]; Lit (Word8 19w)];
                                                                             Con (SOME (Short «::»))
                                                                               [App (Arith Or (WordT W8))
                                                                                  [App (Arith And (WordT W8))
                                                                                     [Lit (Word8 128w);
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
                                                                                               Lit (Word8 8w)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 7w)]];
                                                                                   App (Arith Or (WordT W8))
                                                                                     [App (Arith And (WordT W8))
                                                                                        [Lit (Word8 15w);
                                                                                         App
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
                                                                                                     Lit (Word8 4w)];
                                                                                                  Lit (Word8 3w)];
                                                                                               Lit (Word8 120w)];
                                                                                            Lit (Word8 3w)]];
                                                                                      Lit (Word8 80w)]];
                                                                                Con (SOME (Short «::»))
                                                                                  [App (Arith Or (WordT W8))
                                                                                     [App (Arith And (WordT W8))
                                                                                        [Lit (Word8 15w);
                                                                                         App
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
                                                                                                     Lit (Word8 4w)];
                                                                                                  Lit (Word8 3w)];
                                                                                               Lit (Word8 120w)];
                                                                                            Lit (Word8 3w)]];
                                                                                      Lit (Word8 240w)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Word8 3w);
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]])))) -/
def riscv_enc_arith_addoverflow_v : v :=
  Closure (merge_env riscvProg_env_30 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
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
                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 8))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 7))]],
                      Lit (Word8 (n2w 79))],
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
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 147)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 207)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 255)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 255)),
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
                                                                                      (implode (lit "v1")))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v2")))],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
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
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v3")))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v2")))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v3")))],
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
                                                                                                              "v4")))],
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
                                                                                [App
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
                                                                                              Lit (Word8 (n2w 4))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 120))],
                                                                                  Lit (Word8 (n2w 3))]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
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
                                                                                                                          "v4")))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 4))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8 (n2w 120))],
                                                                                              Lit (Word8 (n2w 3))]],
                                                                                      Lit (Word8 (n2w 240))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [App (ast.Arith ast.Or (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W8))
                                                                                            [Lit (Word8 (n2w 240)),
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
                                                                                                                120))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 4))]],
                                                                                          Lit (Word8 (n2w 15))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W8))
                                                                                            [Lit (Word8 (n2w 1)),
                                                                                              App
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
                                                                                                                              "v4")))],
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
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 8))],
                                                                                                  Lit (Word8 (n2w 3))]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [App
                                                                                                (ast.Arith ast.Or
                                                                                                  (WordT W8))
                                                                                                [App
                                                                                                    (ast.Arith ast.And
                                                                                                      (WordT W8))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 128)),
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
                                                                                                                        8))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                7))]],
                                                                                                  Lit (Word8 (n2w 19))],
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
                                                                                                                128)),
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
                                                                                                                            8))],
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        3))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    7))]],
                                                                                                      App
                                                                                                        (ast.Arith
                                                                                                          ast.Or
                                                                                                          (WordT W8))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    15)),
                                                                                                              App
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
                                                                                                                      (n2w
                                                                                                                        3))]],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                80))]],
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
                                                                                                              ast.And
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    15)),
                                                                                                              App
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
                                                                                                                      (n2w
                                                                                                                        3))]],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                240))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w 3)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]))))

/- HOL4: riscvProg_env_31 = write «riscv_enc_arith_addoverflow» riscv_enc_arith_addoverflow_v riscvProg_env_30 -/
def riscvProg_env_31 : sem_env v :=
  write (implode (lit "riscv_enc_arith_addoverflow")) riscv_enc_arith_addoverflow_v riscvProg_env_30

/- HOL4: riscv_enc_arith_addcarry_v =
  Closure (merge_env riscvProg_env_31 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Short «::»))
                [Lit (Word8 179w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 63w);
                    Con (SOME (Short «::»))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 240w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 1w);
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                         Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]]; Lit (Word8 51w)];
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                                  Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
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
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                           Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                  Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 4w)]];
                                      App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]]];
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
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
                                               App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 15w);
                                                     App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                           Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 48w)]];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                              Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 4w)]];
                                                  App (Arith And (WordT W8))
                                                    [Lit (Word8 15w);
                                                     App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                           Lit (Word8 120w)]; Lit (Word8 3w)]]];
                                               Con (SOME (Short «::»))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 1w);
                                                     App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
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
                                                                               [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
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
                                                                                  [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
                                                           App (Arith And (WordT W8))
                                                             [Lit (Word8 15w);
                                                              App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 120w)]; Lit (Word8 3w)]]];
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
                                                                                  [Var (Short «v1»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 4w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 120w)]; Lit (Word8 3w)]];
                                                              Lit (Word8 240w)];
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 1w);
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
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v1»)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 8w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 7w)]];
                                                                       Lit (Word8 63w)];
                                                                    Con (SOME (Short «::»))
                                                                      [App (Arith Or (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [Lit (Word8 15w);
                                                                             App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (Arith (Shift Lsr) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v1»)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 4w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 120w)];
                                                                                Lit (Word8 3w)]]; Lit (Word8 240w)];
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 1w);
                                                                          Con (SOME (Short «::»))
                                                                            [App (Arith Or (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [Lit (Word8 128w);
                                                                                   App (Arith (Shift Lsl) (WordT W8))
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
                                                                                            Lit (Word8 8w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 7w)]]; Lit (Word8 51w)];
                                                                             Con (SOME (Short «::»))
                                                                               [App (Arith Or (WordT W8))
                                                                                  [App (Arith And (WordT W8))
                                                                                     [Lit (Word8 128w);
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
                                                                                               Lit (Word8 8w)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 7w)]];
                                                                                   App (Arith Or (WordT W8))
                                                                                     [App (Arith And (WordT W8))
                                                                                        [Lit (Word8 15w);
                                                                                         App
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
                                                                                                     Lit (Word8 4w)];
                                                                                                  Lit (Word8 3w)];
                                                                                               Lit (Word8 120w)];
                                                                                            Lit (Word8 3w)]];
                                                                                      Lit (Word8 96w)]];
                                                                                Con (SOME (Short «::»))
                                                                                  [App (Arith Or (WordT W8))
                                                                                     [App (Arith And (WordT W8))
                                                                                        [Lit (Word8 15w);
                                                                                         App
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
                                                                                                     Lit (Word8 4w)];
                                                                                                  Lit (Word8 3w)];
                                                                                               Lit (Word8 120w)];
                                                                                            Lit (Word8 3w)]];
                                                                                      Lit (Word8 240w)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Word8 1w);
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]])))) -/
def riscv_enc_arith_addcarry_v : v :=
  Closure (merge_env riscvProg_env_31 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 179)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 63)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.And (WordT W8))
                        [Lit (Word8 (n2w 240)),
                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v4")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 120))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 1)),
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v4")))],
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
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
                                                                                      (implode (lit "v4")))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4")))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 4))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 120))],
                                                                  Lit (Word8 (n2w 3))]],
                                                          Lit (Word8 (n2w 48))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith ast.Or (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [Lit (Word8 (n2w 240)),
                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v3")))],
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
                                                                                      Lit (Word8 (n2w 8))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 7))]],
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
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v1")))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 4))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 120))],
                                                                              Lit (Word8 (n2w 3))]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App (ast.Arith ast.Or (WordT W8))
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
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 120))],
                                                                                  Lit (Word8 (n2w 3))]],
                                                                          Lit (Word8 (n2w 240))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 1)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 179)),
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
                                                                                                          (n2w 8))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 7))]],
                                                                                      Lit (Word8 (n2w 63))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [App (ast.Arith ast.Or (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W8))
                                                                                            [Lit (Word8 (n2w 15)),
                                                                                              App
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
                                                                                                (implode (lit "::"))))
                                                                                            [App
                                                                                                (ast.Arith ast.Or
                                                                                                  (WordT W8))
                                                                                                [App
                                                                                                    (ast.Arith ast.And
                                                                                                      (WordT W8))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 128)),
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
                                                                                                                        8))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                7))]],
                                                                                                  Lit (Word8 (n2w 51))],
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
                                                                                                                128)),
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
                                                                                                                            8))],
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        3))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    7))]],
                                                                                                      App
                                                                                                        (ast.Arith
                                                                                                          ast.Or
                                                                                                          (WordT W8))
                                                                                                        [App
                                                                                                            (ast.Arith
                                                                                                              ast.And
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    15)),
                                                                                                              App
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
                                                                                                                      (n2w
                                                                                                                        3))]],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                96))]],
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
                                                                                                              ast.And
                                                                                                              (WordT
                                                                                                                W8))
                                                                                                            [Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    15)),
                                                                                                              App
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
                                                                                                                      (n2w
                                                                                                                        3))]],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                240))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w 1)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]))))

/- HOL4: riscvProg_env_32 = write «riscv_enc_arith_addcarry» riscv_enc_arith_addcarry_v riscvProg_env_31 -/
def riscvProg_env_32 : sem_env v :=
  write (implode (lit "riscv_enc_arith_addcarry")) riscv_enc_arith_addcarry_v riscvProg_env_31

/- HOL4: riscv_enc_arith_longmul_v =
  Closure (merge_env riscvProg_env_32 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]]; Lit (Word8 51w)];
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
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                          Lit (Word8 48w)]];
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
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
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
                               [Lit (Word8 1w);
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                            Lit (Word8 7w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]];
                             Lit (Word8 2w)];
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
                                      Lit (Word8 7w)]]; Lit (Word8 51w)];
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
                                        [Lit (Word8 240w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                           Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                  Lit (Word8 120w)]; Lit (Word8 3w)]; Lit (Word8 4w)]];
                                      App (Arith And (WordT W8))
                                        [Lit (Word8 15w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 1w);
                                            App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                           Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 3w)];
                                                  Lit (Word8 8w)]; Lit (Word8 3w)]]; Lit (Word8 2w)];
                                      Con (SOME (Short «[]»)) []]]]]]]]])))) -/
def riscv_enc_arith_longmul_v : v :=
  Closure (merge_env riscvProg_env_32 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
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
                          Lit (Word8 (n2w 48))]],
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
                                                        [Ident («namespace».Short (implode (lit "v4")))],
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
                                [Lit (Word8 (n2w 1)),
                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v4")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 7))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 8))],
                                      Lit (Word8 (n2w 3))]],
                              Lit (Word8 (n2w 2))],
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
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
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
                                                                [Ident («namespace».Short (implode (lit "v2")))],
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v4")))],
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
                                                [Lit (Word8 (n2w 1)),
                                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v4")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 7))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 8))],
                                                      Lit (Word8 (n2w 3))]],
                                              Lit (Word8 (n2w 2))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))))

/- HOL4: riscvProg_env_33 = write «riscv_enc_arith_longmul» riscv_enc_arith_longmul_v riscvProg_env_32 -/
def riscvProg_env_33 : sem_env v :=
  write (implode (lit "riscv_enc_arith_longmul")) riscv_enc_arith_longmul_v riscvProg_env_32

/- HOL4: riscv_enc_arith_longdiv_v =
  Closure (merge_env riscvProg_env_33 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Fun «v5»
                (Con (SOME (Short «::»))
                   [Lit (Word8 19w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))))) -/
def riscv_enc_arith_longdiv_v : v :=
  Closure (merge_env riscvProg_env_33 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 19)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))

/- HOL4: riscvProg_env_34 = write «riscv_enc_arith_longdiv» riscv_enc_arith_longdiv_v riscvProg_env_33 -/
def riscvProg_env_34 : sem_env v :=
  write (implode (lit "riscv_enc_arith_longdiv")) riscv_enc_arith_longdiv_v riscvProg_env_33

/- HOL4: riscv_enc_arith_div_v =
  Closure (merge_env riscvProg_env_34 (merge_env arm8Prog_env_71 init_env)) «v1»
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
                          Lit (Word8 2w)]; Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_div_v : v :=
  Closure (merge_env riscvProg_env_34 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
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
                            Lit (Word8 (n2w 2))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_35 = write «riscv_enc_arith_div» riscv_enc_arith_div_v riscvProg_env_34 -/
def riscvProg_env_35 : sem_env v :=
  write (implode (lit "riscv_enc_arith_div")) riscv_enc_arith_div_v riscvProg_env_34

/- HOL4: riscv_enc_arith_ror_imm_v =
  Closure (merge_env riscvProg_env_35 (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                          Lit (Word8 7w)]]; Lit (Word8 95w)];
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
                                Lit (Word8 12w)]; Lit (Word8 2w)]];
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
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                               Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                   Lit (Word8 7w)]]; Lit (Word8 19w)];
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
                                                                   [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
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
                                                                [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                             (Var (Short «k»)))]; Lit (Word8 2w)]; Lit (Word8 6w)];
                                               Lit (Word8 2w)]; Lit (Word8 12w)]; Lit (Word8 2w)]];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                     Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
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
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]];
                                            App (Arith Or (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 15w);
                                                  App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                        Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 96w)]];
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 15w);
                                                  App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                        Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 240w)];
                                            Con (SOME (Short «::»)) [Lit (Word8 1w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def riscv_enc_arith_ror_imm_v : v :=
  Closure (merge_env riscvProg_env_35 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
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
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    Lit (Word8 (n2w 95))],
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
                                                                      (App (ast.Arith ast.Sub IntT)
                                                                        [Lit (IntLit (int_of_num 64)),
                                                                          Let (some (implode (lit "k")))
                                                                            (Ident
                                                                              («namespace».Short (implode (lit "v3"))))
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
                                                                Lit (Word8 (n2w 2))],
                                                            Lit (Word8 (n2w 6))],
                                                        Lit (Word8 (n2w 2))],
                                                    Lit (Word8 (n2w 12))],
                                                Lit (Word8 (n2w 2))]],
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
                                                                                    (implode (lit "v1")))],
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
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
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
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 4))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 120))],
                                                                Lit (Word8 (n2w 3))]],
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
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 4))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 120))],
                                                                Lit (Word8 (n2w 3))]],
                                                        Lit (Word8 (n2w 240))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 1)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: riscvProg_env_36 = write «riscv_enc_arith_ror_imm» riscv_enc_arith_ror_imm_v riscvProg_env_35 -/
def riscvProg_env_36 : sem_env v :=
  write (implode (lit "riscv_enc_arith_ror_imm")) riscv_enc_arith_ror_imm_v riscvProg_env_35

/- HOL4: riscv_enc_arith_asr_imm_v =
  Closure (merge_env riscvProg_env_36 (merge_env arm8Prog_env_71 init_env)) «v1»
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
                      [App (Arith Or (WordT W8))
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
                                                    (Var (Short «k»)))]; Lit (Word8 2w)]; Lit (Word8 6w)];
                                      Lit (Word8 2w)]; Lit (Word8 12w)]; Lit (Word8 2w)]]; Lit (Word8 64w)];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def riscv_enc_arith_asr_imm_v : v :=
  Closure (merge_env riscvProg_env_36 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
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
                      [App (ast.Arith ast.Or (WordT W8))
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
                            Lit (Word8 (n2w 64))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: riscvProg_env_37 = write «riscv_enc_arith_asr_imm» riscv_enc_arith_asr_imm_v riscvProg_env_36 -/
def riscvProg_env_37 : sem_env v :=
  write (implode (lit "riscv_enc_arith_asr_imm")) riscv_enc_arith_asr_imm_v riscvProg_env_36

/- HOL4: riscv_enc_arith_lsr_imm_v =
  Closure (merge_env riscvProg_env_37 (merge_env arm8Prog_env_71 init_env)) «v1»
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
def riscv_enc_arith_lsr_imm_v : v :=
  Closure (merge_env riscvProg_env_37 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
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

/- HOL4: riscvProg_env_38 = write «riscv_enc_arith_lsr_imm» riscv_enc_arith_lsr_imm_v riscvProg_env_37 -/
def riscvProg_env_38 : sem_env v :=
  write (implode (lit "riscv_enc_arith_lsr_imm")) riscv_enc_arith_lsr_imm_v riscvProg_env_37

end riscvProg
