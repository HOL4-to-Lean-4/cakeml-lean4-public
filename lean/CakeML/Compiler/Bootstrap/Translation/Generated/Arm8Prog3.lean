import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog2
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm8Prog
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open arm7Prog (arm7Prog_env_79)
open arm8 (ShiftType)
open arm8_target (arm8_config arm8_enc)
open asm (AddCarry AddOverflow Addr Binop Call Const Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Skip Store Store16 Store32 Store8 SubOverflow addr asm asm_config binop cmp inst memop reg_imm)
open ast (Andalso App Asr BoolT Compare Con Equality FromTo Fun Ident If IntLit IntT Leq Let ListAppend Lit Log Lsl Lsr Lt Mat Opapp Orelse Pcon Pvar Ror RoundDown StrLit W64 W8 Word64 Word8 WordT div_round exp lop op opb pat prim_type shift test word_size)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE WORD build_state no_change_refs)
open mlstring (implode mlstring)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open semanticPrimitives (Closure Conv ExnStamp Litv Recclosure Refv TypeStamp W8array sem_env stamp state store_v v)

/- HOL4: arm8_enc_arith_addcarry_v =
  Closure (merge_env arm8Prog_env_41 (merge_env arm7Prog_env_79 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Fun «v6»
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v6»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                          Lit (Word8 3w)]; Lit (Word8 5w)]; Lit (Word8 31w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v6»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 241w);
                          App ListAppend
                            [Mat
                               (Con (SOME (Short «Arm8»))
                                  [App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0xBA40080200000000w)]])
                               [(Pcon (SOME (Short «Arm8»)) [Pvar «v1»],
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [Var (Short «v1»); Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                       Lit (Word8 0w)];
                                    Con (SOME (Short «::»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [App (Arith And (WordT W64))
                                                     [App (Arith (Shift Lsl) (WordT W64))
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [Var (Short «v1»); Lit (Word64 40w)]; Lit (Word64 32w)];
                                                      Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                       Con (SOME (Short «::»))
                                         [App (Arith (Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                               [App (FromTo (WordT W64) IntT)
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith And (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (Arith (Shift Lsr) (WordT W64))
                                                              [Var (Short «v1»); Lit (Word64 48w)]; Lit (Word64 32w)];
                                                         Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                             Lit (Word8 0w)];
                                          Con (SOME (Short «::»))
                                            [App (Arith (Shift Lsl) (WordT W8))
                                               [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [App (Arith And (WordT W64))
                                                           [App (Arith (Shift Lsl) (WordT W64))
                                                              [App (Arith (Shift Lsr) (WordT W64))
                                                                 [Var (Short «v1»); Lit (Word64 56w)]; Lit (Word64 32w)];
                                                            Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                                Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                                (Pcon (SOME (Short «Badcode»)) [Pvar «v2»],
                                 Con (SOME (Short «::»))
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»))
                                      [Lit (Word8 0w);
                                       Con (SOME (Short «::»))
                                         [Lit (Word8 0w);
                                          Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                            Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                   App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]; Lit (Word8 3w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                               Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)];
                                            Lit (Word8 248w)]; Lit (Word8 3w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 186w);
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v6»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]; Lit (Word8 3w)];
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 128w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 210w);
                                                     Con (SOME (Short «::»))
                                                       [App (Arith Or (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v6»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 56w)];
                                                                 Lit (Word8 3w)]; Lit (Word8 5w)];
                                                           App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith And (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v6»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith And (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v6»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 6w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 24w)]; Lit (Word8 3w)];
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 31w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]])))) -/
def arm8_enc_arith_addcarry_v : v :=
  Closure (merge_env arm8Prog_env_41 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v6"))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v6")))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 56))],
                          Lit (Word8 (n2w 3))],
                      Lit (Word8 (n2w 5))],
                  Lit (Word8 (n2w 31))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v6")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 6))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 24))],
                      Lit (Word8 (n2w 3))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 241)),
                          App ListAppend
                            [Mat
                                (Con (some («namespace».Short (implode (lit "Arm8"))))
                                  [App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v4")))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 248))]]],
                                                    Lit (Word64 (n2w 3))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 5))],
                                        Lit (Word64 (n2w 13420735694247034880))]])
                                [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v1"))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 1095216660480))],
                                                        Lit (Word64 (n2w 32))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [Ident («namespace».Short (implode (lit "v1"))),
                                                                        Lit (Word64 (n2w 40))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 1095216660480))],
                                                            Lit (Word64 (n2w 32))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [App (FromTo (WordT W64) IntT)
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v1"))),
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 1095216660480))],
                                                                Lit (Word64 (n2w 32))]]],
                                                    Lit (Word8 (n2w 0))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.And (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1"))),
                                                                                Lit (Word64 (n2w 56))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 1095216660480))],
                                                                    Lit (Word64 (n2w 32))]]],
                                                        Lit (Word8 (n2w 0))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                                  (Pcon (some («namespace».Short (implode (lit "Badcode"))))
                                      [Pvar (implode (lit "v2"))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v4")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 56))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 5))],
                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v4")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 6))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 24))],
                                          Lit (Word8 (n2w 3))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v5")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))],
                                              Lit (Word8 (n2w 3))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 186)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v6")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))],
                                                      Lit (Word8 (n2w 3))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 0)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 128)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 210)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                            [App (ast.Arith ast.And (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v6")))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 56))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 5))],
                                                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith ast.And (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v6")))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 248))],
                                                                          Lit (Word8 (n2w 3))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                                                    (lit "v6")))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 6))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 24))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 31)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 154)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]]]]]]]]]]]]]]]))))

/- HOL4: arm8Prog_env_42 = write «arm8_enc_arith_addcarry» arm8_enc_arith_addcarry_v arm8Prog_env_41 -/
def arm8Prog_env_42 : sem_env v :=
  write (implode (lit "arm8_enc_arith_addcarry")) arm8_enc_arith_addcarry_v arm8Prog_env_41

/- HOL4: arm8_enc_arith_longmul_v =
  Closure (merge_env arm8Prog_env_42 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                          Lit (Word8 3w)]; Lit (Word8 5w)];
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                                Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 124w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 155w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                         Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 248w)]; Lit (Word8 3w)]];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                               Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                                   Lit (Word8 124w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]; Lit (Word8 3w)];
                                   Con (SOME (Short «::»)) [Lit (Word8 155w); Con (SOME (Short «[]»)) []]]]]]]]])))) -/
def arm8_enc_arith_longmul_v : v :=
  Closure (merge_env arm8Prog_env_42 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 56))],
                          Lit (Word8 (n2w 3))],
                      Lit (Word8 (n2w 5))],
                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 248))],
                      Lit (Word8 (n2w 3))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 6))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 24))],
                          Lit (Word8 (n2w 3))],
                      Lit (Word8 (n2w 124))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 248))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 192))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 155)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 56))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 5))],
                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 248))],
                                      Lit (Word8 (n2w 3))]],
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
                                                      Lit (Word8 (n2w 6))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 24))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 124))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v4")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 155)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))))

/- HOL4: arm8Prog_env_43 = write «arm8_enc_arith_longmul» arm8_enc_arith_longmul_v arm8Prog_env_42 -/
def arm8Prog_env_43 : sem_env v :=
  write (implode (lit "arm8_enc_arith_longmul")) arm8_enc_arith_longmul_v arm8Prog_env_42

/- HOL4: arm8_enc_arith_longdiv_v =
  Closure (merge_env arm8Prog_env_43 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Fun «v5»
                (Con (SOME (Short «::»))
                   [Lit (Word8 31w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 32w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 3w); Con (SOME (Short «::»)) [Lit (Word8 213w); Con (SOME (Short «[]»)) []]]]]))))) -/
def arm8_enc_arith_longdiv_v : v :=
  Closure (merge_env arm8Prog_env_43 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 31)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 32)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 3)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 213)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))

/- HOL4: arm8Prog_env_44 = write «arm8_enc_arith_longdiv» arm8_enc_arith_longdiv_v arm8Prog_env_43 -/
def arm8Prog_env_44 : sem_env v :=
  write (implode (lit "arm8_enc_arith_longdiv")) arm8_enc_arith_longdiv_v arm8Prog_env_43

/- HOL4: arm8_enc_arith_div_v =
  Closure (merge_env arm8Prog_env_44 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 12w)];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]; Lit (Word8 192w)];
                    Con (SOME (Short «::»)) [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_div_v : v :=
  Closure (merge_env arm8Prog_env_44 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 24))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 12))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 192))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 154)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_45 = write «arm8_enc_arith_div» arm8_enc_arith_div_v arm8Prog_env_44 -/
def arm8Prog_env_45 : sem_env v :=
  write (implode (lit "arm8_enc_arith_div")) arm8_enc_arith_div_v arm8Prog_env_44

/- HOL4: arm8_enc_arith_ror_imm_v =
  Closure (merge_env arm8Prog_env_45 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [Let (SOME «k») (Var (Short «v3»))
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                                Lit (Word8 2w)]; Lit (Word8 252w)]; Lit (Word8 2w)]; Lit (Word8 2w)];
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]; Lit (Word8 192w)];
                    Con (SOME (Short «::»)) [Lit (Word8 147w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_ror_imm_v : v :=
  Closure (merge_env arm8Prog_env_45 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                                          (If
                                            (App (ast.Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (App (ast.Arith ast.Sub IntT)
                                              [Lit (IntLit (int_of_num 0)),
                                                Ident («namespace».Short (implode (lit "k")))])
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Lit (Word8 (n2w 2))],
                                Lit (Word8 (n2w 252))],
                            Lit (Word8 (n2w 2))],
                        Lit (Word8 (n2w 2))],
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
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 192))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 147)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_46 = write «arm8_enc_arith_ror_imm» arm8_enc_arith_ror_imm_v arm8Prog_env_45 -/
def arm8Prog_env_46 : sem_env v :=
  write (implode (lit "arm8_enc_arith_ror_imm")) arm8_enc_arith_ror_imm_v arm8Prog_env_45

/- HOL4: arm8_enc_arith_asr_imm_v =
  Closure (merge_env arm8Prog_env_46 (merge_env arm7Prog_env_79 init_env)) «v6»
    (Fun «v7»
       (Fun «v8»
          (Mat
             (App Opapp
                [Var (Short «decodebitmasks»);
                 Con NONE
                   [Lit (Word8 128w);
                    Con NONE
                      [Lit (Word8 252w);
                       Con NONE
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [Let (SOME «k») (Var (Short «v8»))
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                     (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                             Lit (Word8 2w)]; App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]]])
             [(Pcon (SOME (Short «None»)) [],
               Con (SOME (Short «::»))
                 [Lit (Word8 31w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 32w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 3w); Con (SOME (Short «::»)) [Lit (Word8 213w); Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Some»)) [Pvar «v5»],
               Mat (Var (Short «v5»))
                 [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                   Mat
                     (If
                        (Log Andalso
                           (App (Test (Compare Lt) IntT)
                              [Let (SOME «k») (Var (Short «v8»))
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                    (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)));
                               Lit (IntLit 64)])
                           (App Equality
                              [App Opapp
                                 [Var (Short «decodebitmasks»);
                                  Con NONE
                                    [Lit (Word8 128w);
                                     Con NONE
                                       [Lit (Word8 252w);
                                        Con NONE
                                          [App (Arith (Shift Lsl) (WordT W8))
                                             [App (FromTo IntT (WordT W8))
                                                [Let (SOME «k») (Var (Short «v8»))
                                                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                      (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                      (Var (Short «k»)))]; Lit (Word8 2w)];
                                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]]];
                               Con (SOME (Short «Some»)) [Con NONE [Var (Short «v4»); Var (Short «v3»)]]]))
                        (Con (SOME (Short «Arm8»))
                           [App (Arith Or (WordT W64))
                              [App (Arith (Shift Lsl) (WordT W64))
                                 [App (Arith (Shift Lsl) (WordT W64))
                                    [App (Arith (Shift Lsr) (WordT W64))
                                       [App (FromTo IntT (WordT W64))
                                          [App (FromTo (WordT W8) IntT)
                                             [App (Arith And (WordT W8))
                                                [App (Arith (Shift Lsl) (WordT W8))
                                                   [App (FromTo IntT (WordT W8))
                                                      [Let (SOME «k») (Var (Short «v8»))
                                                         (If
                                                            (App (Test (Compare Lt) IntT)
                                                               [Var (Short «k»); Lit (IntLit 0)])
                                                            (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                            (Var (Short «k»)))]; Lit (Word8 2w)]; Lit (Word8 252w)]]];
                                        Lit (Word64 2w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
                               App (Arith Or (WordT W64))
                                 [App (Arith (Shift Lsl) (WordT W64))
                                    [App (Arith (Shift Lsl) (WordT W64))
                                       [App (Arith (Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                             [App (FromTo (WordT W8) IntT)
                                                [App (Arith And (WordT W8))
                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                    Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                     Lit (Word64 5w)];
                                  App (Arith Or (WordT W64))
                                    [App (Arith (Shift Lsl) (WordT W64))
                                       [App (Arith (Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                             [App (FromTo (WordT W8) IntT)
                                                [App (Arith And (WordT W8))
                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v6»)]; Lit (Word8 3w)];
                                                    Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                     Lit (Word64 0x9340FC0000000000w)]]]])
                        (Con (SOME (Short «Badcode»))
                           [Con (SOME (Short «::»))
                              [Lit (Char #"B");
                               Con (SOME (Short «::»))
                                 [Lit (Char #"i");
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"t");
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"f");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"i");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"e");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"l");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"d");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"M");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"o");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"v");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]))
                     [(Pcon (SOME (Short «Arm8»)) [Pvar «v1»],
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64)) [Var (Short «v1»); Lit (Word64 0xFF00000000w)];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 40w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v1»); Lit (Word64 48w)]; Lit (Word64 32w)];
                                               Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «[]»)) []]]]]);
                      (Pcon (SOME (Short «Badcode»)) [Pvar «v2»],
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])])]))) -/
def arm8_enc_arith_asr_imm_v : v :=
  Closure (merge_env arm8Prog_env_46 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "decodebitmasks"))),
              Con none
                [Lit (Word8 (n2w 128)),
                  Con none
                    [Lit (Word8 (n2w 252)),
                      Con none
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v8"))))
                                    (If
                                      (App (ast.Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (App (ast.Arith ast.Sub IntT)
                                        [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                                      (Ident («namespace».Short (implode (lit "k")))))],
                              Lit (Word8 (n2w 2))],
                          App (ast.Test (Compare Lt) IntT)
                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 31)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 32)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 3)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 213)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat
                      (If
                        (Log Andalso
                          (App (ast.Test (Compare Lt) IntT)
                            [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v8"))))
                                (If
                                  (App (ast.Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (App (ast.Arith ast.Sub IntT)
                                    [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                                  (Ident («namespace».Short (implode (lit "k"))))),
                              Lit (IntLit (int_of_num 64))])
                          (App Equality
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "decodebitmasks"))),
                                  Con none
                                    [Lit (Word8 (n2w 128)),
                                      Con none
                                        [Lit (Word8 (n2w 252)),
                                          Con none
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Let (some (implode (lit "k")))
                                                        (Ident («namespace».Short (implode (lit "v8"))))
                                                        (If
                                                          (App (ast.Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (App (ast.Arith ast.Sub IntT)
                                                            [Lit (IntLit (int_of_num 0)),
                                                              Ident («namespace».Short (implode (lit "k")))])
                                                          (Ident («namespace».Short (implode (lit "k")))))],
                                                  Lit (Word8 (n2w 2))],
                                              App (ast.Test (Compare Lt) IntT)
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      Ident («namespace».Short (implode (lit "v3")))]]]))
                        (Con (some («namespace».Short (implode (lit "Arm8"))))
                          [App (ast.Arith ast.Or (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Let (some (implode (lit "k")))
                                                                  (Ident («namespace».Short (implode (lit "v8"))))
                                                                  (If
                                                                    (App (ast.Test (Compare Lt) IntT)
                                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                                        Lit (IntLit (int_of_num 0))])
                                                                    (App (ast.Arith ast.Sub IntT)
                                                                      [Lit (IntLit (int_of_num 0)),
                                                                        Ident («namespace».Short (implode (lit "k")))])
                                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                                            Lit (Word8 (n2w 2))],
                                                        Lit (Word8 (n2w 252))]]],
                                            Lit (Word64 (n2w 2))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 16))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [App (FromTo (WordT W8) IntT)
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v7")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 248))]]],
                                                Lit (Word64 (n2w 3))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 5))],
                                    App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [App (FromTo (WordT W8) IntT)
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v6")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 248))]]],
                                                Lit (Word64 (n2w 3))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 10610757799015088128))]]]])
                        (Con (some («namespace».Short (implode (lit "Badcode"))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 66)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 105)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 116)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 102)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 105)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 101)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 108)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 100)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 77)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 111)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 118)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 101)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]]]]]]]]]))
                      [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (Word64 (n2w 1095216660480))],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v1"))),
                                                              Lit (Word64 (n2w 40))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 1095216660480))],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (Word64 (n2w 48))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Lit (Word64 (n2w 56))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 1095216660480))],
                                                          Lit (Word64 (n2w 32))]]],
                                              Lit (Word8 (n2w 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                        (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v2"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])])])])))

/- HOL4: arm8Prog_env_47 = write «arm8_enc_arith_asr_imm» arm8_enc_arith_asr_imm_v arm8Prog_env_46 -/
def arm8Prog_env_47 : sem_env v :=
  write (implode (lit "arm8_enc_arith_asr_imm")) arm8_enc_arith_asr_imm_v arm8Prog_env_46

/- HOL4: arm8_enc_arith_lsr_imm_v =
  Closure (merge_env arm8Prog_env_47 (merge_env arm7Prog_env_79 init_env)) «v6»
    (Fun «v7»
       (Fun «v8»
          (Mat
             (App Opapp
                [Var (Short «decodebitmasks»);
                 Con NONE
                   [Lit (Word8 128w);
                    Con NONE
                      [Lit (Word8 252w);
                       Con NONE
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [Let (SOME «k») (Var (Short «v8»))
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                     (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                             Lit (Word8 2w)]; App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]]])
             [(Pcon (SOME (Short «None»)) [],
               Con (SOME (Short «::»))
                 [Lit (Word8 31w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 32w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 3w); Con (SOME (Short «::»)) [Lit (Word8 213w); Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Some»)) [Pvar «v5»],
               Mat (Var (Short «v5»))
                 [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                   Mat
                     (If
                        (Log Andalso
                           (App (Test (Compare Lt) IntT)
                              [Let (SOME «k») (Var (Short «v8»))
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                    (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)));
                               Lit (IntLit 64)])
                           (App Equality
                              [App Opapp
                                 [Var (Short «decodebitmasks»);
                                  Con NONE
                                    [Lit (Word8 128w);
                                     Con NONE
                                       [Lit (Word8 252w);
                                        Con NONE
                                          [App (Arith (Shift Lsl) (WordT W8))
                                             [App (FromTo IntT (WordT W8))
                                                [Let (SOME «k») (Var (Short «v8»))
                                                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                      (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                      (Var (Short «k»)))]; Lit (Word8 2w)];
                                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]]];
                               Con (SOME (Short «Some»)) [Con NONE [Var (Short «v4»); Var (Short «v3»)]]]))
                        (Con (SOME (Short «Arm8»))
                           [App (Arith Or (WordT W64))
                              [App (Arith (Shift Lsl) (WordT W64))
                                 [App (Arith (Shift Lsl) (WordT W64))
                                    [App (Arith (Shift Lsr) (WordT W64))
                                       [App (FromTo IntT (WordT W64))
                                          [App (FromTo (WordT W8) IntT)
                                             [App (Arith And (WordT W8))
                                                [App (Arith (Shift Lsl) (WordT W8))
                                                   [App (FromTo IntT (WordT W8))
                                                      [Let (SOME «k») (Var (Short «v8»))
                                                         (If
                                                            (App (Test (Compare Lt) IntT)
                                                               [Var (Short «k»); Lit (IntLit 0)])
                                                            (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                            (Var (Short «k»)))]; Lit (Word8 2w)]; Lit (Word8 252w)]]];
                                        Lit (Word64 2w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
                               App (Arith Or (WordT W64))
                                 [App (Arith (Shift Lsl) (WordT W64))
                                    [App (Arith (Shift Lsl) (WordT W64))
                                       [App (Arith (Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                             [App (FromTo (WordT W8) IntT)
                                                [App (Arith And (WordT W8))
                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                    Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                     Lit (Word64 5w)];
                                  App (Arith Or (WordT W64))
                                    [App (Arith (Shift Lsl) (WordT W64))
                                       [App (Arith (Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                             [App (FromTo (WordT W8) IntT)
                                                [App (Arith And (WordT W8))
                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v6»)]; Lit (Word8 3w)];
                                                    Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                     Lit (Word64 0xD340FC0000000000w)]]]])
                        (Con (SOME (Short «Badcode»))
                           [Con (SOME (Short «::»))
                              [Lit (Char #"B");
                               Con (SOME (Short «::»))
                                 [Lit (Char #"i");
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"t");
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"f");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"i");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"e");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"l");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"d");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"M");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"o");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"v");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]))
                     [(Pcon (SOME (Short «Arm8»)) [Pvar «v1»],
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64)) [Var (Short «v1»); Lit (Word64 0xFF00000000w)];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 40w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v1»); Lit (Word64 48w)]; Lit (Word64 32w)];
                                               Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «[]»)) []]]]]);
                      (Pcon (SOME (Short «Badcode»)) [Pvar «v2»],
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])])]))) -/
def arm8_enc_arith_lsr_imm_v : v :=
  Closure (merge_env arm8Prog_env_47 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "decodebitmasks"))),
              Con none
                [Lit (Word8 (n2w 128)),
                  Con none
                    [Lit (Word8 (n2w 252)),
                      Con none
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v8"))))
                                    (If
                                      (App (ast.Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (App (ast.Arith ast.Sub IntT)
                                        [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                                      (Ident («namespace».Short (implode (lit "k")))))],
                              Lit (Word8 (n2w 2))],
                          App (ast.Test (Compare Lt) IntT)
                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 31)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 32)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 3)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 213)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat
                      (If
                        (Log Andalso
                          (App (ast.Test (Compare Lt) IntT)
                            [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v8"))))
                                (If
                                  (App (ast.Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (App (ast.Arith ast.Sub IntT)
                                    [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                                  (Ident («namespace».Short (implode (lit "k"))))),
                              Lit (IntLit (int_of_num 64))])
                          (App Equality
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "decodebitmasks"))),
                                  Con none
                                    [Lit (Word8 (n2w 128)),
                                      Con none
                                        [Lit (Word8 (n2w 252)),
                                          Con none
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Let (some (implode (lit "k")))
                                                        (Ident («namespace».Short (implode (lit "v8"))))
                                                        (If
                                                          (App (ast.Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (App (ast.Arith ast.Sub IntT)
                                                            [Lit (IntLit (int_of_num 0)),
                                                              Ident («namespace».Short (implode (lit "k")))])
                                                          (Ident («namespace».Short (implode (lit "k")))))],
                                                  Lit (Word8 (n2w 2))],
                                              App (ast.Test (Compare Lt) IntT)
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      Ident («namespace».Short (implode (lit "v3")))]]]))
                        (Con (some («namespace».Short (implode (lit "Arm8"))))
                          [App (ast.Arith ast.Or (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Let (some (implode (lit "k")))
                                                                  (Ident («namespace».Short (implode (lit "v8"))))
                                                                  (If
                                                                    (App (ast.Test (Compare Lt) IntT)
                                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                                        Lit (IntLit (int_of_num 0))])
                                                                    (App (ast.Arith ast.Sub IntT)
                                                                      [Lit (IntLit (int_of_num 0)),
                                                                        Ident («namespace».Short (implode (lit "k")))])
                                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                                            Lit (Word8 (n2w 2))],
                                                        Lit (Word8 (n2w 252))]]],
                                            Lit (Word64 (n2w 2))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 16))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [App (FromTo (WordT W8) IntT)
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v7")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 248))]]],
                                                Lit (Word64 (n2w 3))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 5))],
                                    App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [App (FromTo (WordT W8) IntT)
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v6")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 248))]]],
                                                Lit (Word64 (n2w 3))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 15222443817442476032))]]]])
                        (Con (some («namespace».Short (implode (lit "Badcode"))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 66)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 105)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 116)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 102)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 105)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 101)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 108)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 100)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 77)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 111)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 118)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 101)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]]]]]]]]]))
                      [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (Word64 (n2w 1095216660480))],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v1"))),
                                                              Lit (Word64 (n2w 40))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 1095216660480))],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (Word64 (n2w 48))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Lit (Word64 (n2w 56))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 1095216660480))],
                                                          Lit (Word64 (n2w 32))]]],
                                              Lit (Word8 (n2w 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                        (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v2"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])])])])))

/- HOL4: arm8Prog_env_48 = write «arm8_enc_arith_lsr_imm» arm8_enc_arith_lsr_imm_v arm8Prog_env_47 -/
def arm8Prog_env_48 : sem_env v :=
  write (implode (lit "arm8_enc_arith_lsr_imm")) arm8_enc_arith_lsr_imm_v arm8Prog_env_47

/- HOL4: arm8_enc_arith_lsl_imm_v =
  Closure (merge_env arm8Prog_env_48 (merge_env arm7Prog_env_79 init_env)) «v6»
    (Fun «v7»
       (Fun «v8»
          (Mat
             (App Opapp
                [Var (Short «decodebitmasks»);
                 Con NONE
                   [Lit (Word8 128w);
                    Con NONE
                      [App (Arith Add (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (Arith (Mod RoundDown) IntT)
                                  [Let (SOME «k»)
                                     (App (Arith Sub IntT)
                                        [Lit (IntLit 64);
                                         App (Arith (Mod RoundDown) IntT)
                                           [Let (SOME «k») (Var (Short «v8»))
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                 (Var (Short «k»))); Lit (IntLit 64)]])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 64)]]; Lit (Word8 2w)];
                          Lit (Word8 252w)];
                       Con NONE
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (Arith (Mod RoundDown) IntT)
                                  [Let (SOME «k»)
                                     (App (Arith Sub IntT)
                                        [Lit (IntLit 64);
                                         App (Arith (Mod RoundDown) IntT)
                                           [Let (SOME «k») (Var (Short «v8»))
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                 (Var (Short «k»))); Lit (IntLit 64)]])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 64)]]; Lit (Word8 2w)];
                          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]]])
             [(Pcon (SOME (Short «None»)) [],
               Con (SOME (Short «::»))
                 [Lit (Word8 31w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 32w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 3w); Con (SOME (Short «::»)) [Lit (Word8 213w); Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Some»)) [Pvar «v5»],
               Mat (Var (Short «v5»))
                 [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                   Mat
                     (If
                        (App Equality
                           [App Opapp
                              [Var (Short «decodebitmasks»);
                               Con NONE
                                 [Lit (Word8 128w);
                                  Con NONE
                                    [App (Arith Add (WordT W8))
                                       [App (Arith (Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                             [App (Arith (Mod RoundDown) IntT)
                                                [Let (SOME «k»)
                                                   (App (Arith Sub IntT)
                                                      [Lit (IntLit 64);
                                                       App (Arith (Mod RoundDown) IntT)
                                                         [Let (SOME «k») (Var (Short «v8»))
                                                            (If
                                                               (App (Test (Compare Lt) IntT)
                                                                  [Var (Short «k»); Lit (IntLit 0)])
                                                               (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                               (Var (Short «k»))); Lit (IntLit 64)]])
                                                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                      (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 64)]];
                                           Lit (Word8 2w)]; Lit (Word8 252w)];
                                     Con NONE
                                       [App (Arith (Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                             [App (Arith (Mod RoundDown) IntT)
                                                [Let (SOME «k»)
                                                   (App (Arith Sub IntT)
                                                      [Lit (IntLit 64);
                                                       App (Arith (Mod RoundDown) IntT)
                                                         [Let (SOME «k») (Var (Short «v8»))
                                                            (If
                                                               (App (Test (Compare Lt) IntT)
                                                                  [Var (Short «k»); Lit (IntLit 0)])
                                                               (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
                                                               (Var (Short «k»))); Lit (IntLit 64)]])
                                                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                      (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 64)]];
                                           Lit (Word8 2w)];
                                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]]];
                            Con (SOME (Short «Some»)) [Con NONE [Var (Short «v4»); Var (Short «v3»)]]])
                        (Con (SOME (Short «Arm8»))
                           [App (Arith Or (WordT W64))
                              [App (Arith (Shift Lsl) (WordT W64))
                                 [App (Arith (Shift Lsl) (WordT W64))
                                    [App (Arith (Shift Lsr) (WordT W64))
                                       [App (FromTo IntT (WordT W64))
                                          [App (FromTo (WordT W8) IntT)
                                             [App (Arith And (WordT W8))
                                                [App (Arith (Shift Lsl) (WordT W8))
                                                   [App (FromTo IntT (WordT W8))
                                                      [App (Arith (Mod RoundDown) IntT)
                                                         [Let (SOME «k»)
                                                            (App (Arith Sub IntT)
                                                               [Lit (IntLit 64);
                                                                App (Arith (Mod RoundDown) IntT)
                                                                  [Let (SOME «k») (Var (Short «v8»))
                                                                     (If
                                                                        (App (Test (Compare Lt) IntT)
                                                                           [Var (Short «k»); Lit (IntLit 0)])
                                                                        (App (Arith Sub IntT)
                                                                           [Lit (IntLit 0); Var (Short «k»)])
                                                                        (Var (Short «k»))); Lit (IntLit 64)]])
                                                            (If
                                                               (App (Test (Compare Lt) IntT)
                                                                  [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                               (Var (Short «k»))); Lit (IntLit 64)]]; Lit (Word8 2w)];
                                                 Lit (Word8 252w)]]]; Lit (Word64 2w)]; Lit (Word64 32w)];
                                  Lit (Word64 16w)];
                               App (Arith Or (WordT W64))
                                 [App (Arith (Shift Lsl) (WordT W64))
                                    [App (Arith (Shift Lsl) (WordT W64))
                                       [App (Arith (Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                             [App (FromTo (WordT W8) IntT)
                                                [App (Arith And (WordT W8))
                                                   [App (Arith Add (WordT W8))
                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                         [App (FromTo IntT (WordT W8))
                                                            [App (Arith (Mod RoundDown) IntT)
                                                               [Let (SOME «k»)
                                                                  (App (Arith Sub IntT)
                                                                     [Lit (IntLit 64);
                                                                      App (Arith (Mod RoundDown) IntT)
                                                                        [Let (SOME «k») (Var (Short «v8»))
                                                                           (If
                                                                              (App (Test (Compare Lt) IntT)
                                                                                 [Var (Short «k»); Lit (IntLit 0)])
                                                                              (App (Arith Sub IntT)
                                                                                 [Lit (IntLit 0); Var (Short «k»)])
                                                                              (Var (Short «k»))); Lit (IntLit 64)]])
                                                                  (If
                                                                     (App (Test (Compare Lt) IntT)
                                                                        [Var (Short «k»); Lit (IntLit 0)])
                                                                     (Lit (IntLit 0)) (Var (Short «k»)));
                                                                Lit (IntLit 64)]]; Lit (Word8 2w)]; Lit (Word8 252w)];
                                                    Lit (Word8 252w)]]]; Lit (Word64 2w)]; Lit (Word64 32w)];
                                     Lit (Word64 10w)];
                                  App (Arith Or (WordT W64))
                                    [App (Arith (Shift Lsl) (WordT W64))
                                       [App (Arith (Shift Lsl) (WordT W64))
                                          [App (Arith (Shift Lsr) (WordT W64))
                                             [App (FromTo IntT (WordT W64))
                                                [App (FromTo (WordT W8) IntT)
                                                   [App (Arith And (WordT W8))
                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                         [App (FromTo IntT (WordT W8)) [Var (Short «v7»)];
                                                          Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                           Lit (Word64 32w)]; Lit (Word64 5w)];
                                     App (Arith Or (WordT W64))
                                       [App (Arith (Shift Lsl) (WordT W64))
                                          [App (Arith (Shift Lsr) (WordT W64))
                                             [App (FromTo IntT (WordT W64))
                                                [App (FromTo (WordT W8) IntT)
                                                   [App (Arith And (WordT W8))
                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                         [App (FromTo IntT (WordT W8)) [Var (Short «v6»)];
                                                          Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                           Lit (Word64 32w)]; Lit (Word64 0xD340000000000000w)]]]]])
                        (Con (SOME (Short «Badcode»))
                           [Con (SOME (Short «::»))
                              [Lit (Char #"B");
                               Con (SOME (Short «::»))
                                 [Lit (Char #"i");
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"t");
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"f");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"i");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"e");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"l");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"d");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"M");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"o");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"v");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]))
                     [(Pcon (SOME (Short «Arm8»)) [Pvar «v1»],
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64)) [Var (Short «v1»); Lit (Word64 0xFF00000000w)];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 40w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v1»); Lit (Word64 48w)]; Lit (Word64 32w)];
                                               Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «[]»)) []]]]]);
                      (Pcon (SOME (Short «Badcode»)) [Pvar «v2»],
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])])]))) -/
def arm8_enc_arith_lsl_imm_v : v :=
  Closure (merge_env arm8Prog_env_48 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "decodebitmasks"))),
              Con none
                [Lit (Word8 (n2w 128)),
                  Con none
                    [App (ast.Arith ast.Add (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (ast.Arith (ast.Mod RoundDown) IntT)
                                    [Let (some (implode (lit "k")))
                                        (App (ast.Arith ast.Sub IntT)
                                          [Lit (IntLit (int_of_num 64)),
                                            App (ast.Arith (ast.Mod RoundDown) IntT)
                                              [Let (some (implode (lit "k")))
                                                  (Ident («namespace».Short (implode (lit "v8"))))
                                                  (If
                                                    (App (ast.Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (App (ast.Arith ast.Sub IntT)
                                                      [Lit (IntLit (int_of_num 0)),
                                                        Ident («namespace».Short (implode (lit "k")))])
                                                    (Ident («namespace».Short (implode (lit "k"))))),
                                                Lit (IntLit (int_of_num 64))]])
                                        (If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k"))))),
                                      Lit (IntLit (int_of_num 64))]],
                              Lit (Word8 (n2w 2))],
                          Lit (Word8 (n2w 252))],
                      Con none
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (ast.Arith (ast.Mod RoundDown) IntT)
                                    [Let (some (implode (lit "k")))
                                        (App (ast.Arith ast.Sub IntT)
                                          [Lit (IntLit (int_of_num 64)),
                                            App (ast.Arith (ast.Mod RoundDown) IntT)
                                              [Let (some (implode (lit "k")))
                                                  (Ident («namespace».Short (implode (lit "v8"))))
                                                  (If
                                                    (App (ast.Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (App (ast.Arith ast.Sub IntT)
                                                      [Lit (IntLit (int_of_num 0)),
                                                        Ident («namespace».Short (implode (lit "k")))])
                                                    (Ident («namespace».Short (implode (lit "k"))))),
                                                Lit (IntLit (int_of_num 64))]])
                                        (If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k"))))),
                                      Lit (IntLit (int_of_num 64))]],
                              Lit (Word8 (n2w 2))],
                          App (ast.Test (Compare Lt) IntT)
                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 31)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 32)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 3)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 213)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat
                      (If
                        (App Equality
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "decodebitmasks"))),
                                Con none
                                  [Lit (Word8 (n2w 128)),
                                    Con none
                                      [App (ast.Arith ast.Add (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                      [Let (some (implode (lit "k")))
                                                          (App (ast.Arith ast.Sub IntT)
                                                            [Lit (IntLit (int_of_num 64)),
                                                              App (ast.Arith (ast.Mod RoundDown) IntT)
                                                                [Let (some (implode (lit "k")))
                                                                    (Ident («namespace».Short (implode (lit "v8"))))
                                                                    (If
                                                                      (App (ast.Test (Compare Lt) IntT)
                                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                                          Lit (IntLit (int_of_num 0))])
                                                                      (App (ast.Arith ast.Sub IntT)
                                                                        [Lit (IntLit (int_of_num 0)),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "k")))])
                                                                      (Ident («namespace».Short (implode (lit "k"))))),
                                                                  Lit (IntLit (int_of_num 64))]])
                                                          (If
                                                            (App (ast.Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "k"))),
                                                                Lit (IntLit (int_of_num 0))])
                                                            (Lit (IntLit (int_of_num 0)))
                                                            (Ident («namespace».Short (implode (lit "k"))))),
                                                        Lit (IntLit (int_of_num 64))]],
                                                Lit (Word8 (n2w 2))],
                                            Lit (Word8 (n2w 252))],
                                        Con none
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                      [Let (some (implode (lit "k")))
                                                          (App (ast.Arith ast.Sub IntT)
                                                            [Lit (IntLit (int_of_num 64)),
                                                              App (ast.Arith (ast.Mod RoundDown) IntT)
                                                                [Let (some (implode (lit "k")))
                                                                    (Ident («namespace».Short (implode (lit "v8"))))
                                                                    (If
                                                                      (App (ast.Test (Compare Lt) IntT)
                                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                                          Lit (IntLit (int_of_num 0))])
                                                                      (App (ast.Arith ast.Sub IntT)
                                                                        [Lit (IntLit (int_of_num 0)),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "k")))])
                                                                      (Ident («namespace».Short (implode (lit "k"))))),
                                                                  Lit (IntLit (int_of_num 64))]])
                                                          (If
                                                            (App (ast.Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "k"))),
                                                                Lit (IntLit (int_of_num 0))])
                                                            (Lit (IntLit (int_of_num 0)))
                                                            (Ident («namespace».Short (implode (lit "k"))))),
                                                        Lit (IntLit (int_of_num 64))]],
                                                Lit (Word8 (n2w 2))],
                                            App (ast.Test (Compare Lt) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Ident («namespace».Short (implode (lit "v3")))]]])
                        (Con (some («namespace».Short (implode (lit "Arm8"))))
                          [App (ast.Arith ast.Or (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                                  [Let (some (implode (lit "k")))
                                                                      (App (ast.Arith ast.Sub IntT)
                                                                        [Lit (IntLit (int_of_num 64)),
                                                                          App (ast.Arith (ast.Mod RoundDown) IntT)
                                                                            [Let (some (implode (lit "k")))
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v8"))))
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
                                                                                      (implode (lit "k"))))),
                                                                              Lit (IntLit (int_of_num 64))]])
                                                                      (If
                                                                        (App (ast.Test (Compare Lt) IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "k"))),
                                                                            Lit (IntLit (int_of_num 0))])
                                                                        (Lit (IntLit (int_of_num 0)))
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "k"))))),
                                                                    Lit (IntLit (int_of_num 64))]],
                                                            Lit (Word8 (n2w 2))],
                                                        Lit (Word8 (n2w 252))]]],
                                            Lit (Word64 (n2w 2))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 16))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [App (FromTo (WordT W8) IntT)
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith ast.Add (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                                          [Let (some (implode (lit "k")))
                                                                              (App (ast.Arith ast.Sub IntT)
                                                                                [Lit (IntLit (int_of_num 64)),
                                                                                  App
                                                                                    (ast.Arith (ast.Mod RoundDown) IntT)
                                                                                    [Let (some (implode (lit "k")))
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v8"))))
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
                                                                                              (implode (lit "k"))))),
                                                                                      Lit (IntLit (int_of_num 64))]])
                                                                              (If
                                                                                (App (ast.Test (Compare Lt) IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "k"))),
                                                                                    Lit (IntLit (int_of_num 0))])
                                                                                (Lit (IntLit (int_of_num 0)))
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "k"))))),
                                                                            Lit (IntLit (int_of_num 64))]],
                                                                    Lit (Word8 (n2w 2))],
                                                                Lit (Word8 (n2w 252))],
                                                            Lit (Word8 (n2w 252))]]],
                                                Lit (Word64 (n2w 2))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 10))],
                                    App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v7")))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 248))]]],
                                                    Lit (Word64 (n2w 3))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 5))],
                                        App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v6")))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 248))]]],
                                                    Lit (Word64 (n2w 3))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 15222166740512276480))]]]]])
                        (Con (some («namespace».Short (implode (lit "Badcode"))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 66)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 105)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 116)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 102)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 105)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 101)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 108)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 100)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 77)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 111)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 118)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 101)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]]]]]]]]]))
                      [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (Word64 (n2w 1095216660480))],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v1"))),
                                                              Lit (Word64 (n2w 40))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 1095216660480))],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (Word64 (n2w 48))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Lit (Word64 (n2w 56))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 1095216660480))],
                                                          Lit (Word64 (n2w 32))]]],
                                              Lit (Word8 (n2w 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                        (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v2"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])])])])))

/- HOL4: arm8Prog_env_49 = write «arm8_enc_arith_lsl_imm» arm8_enc_arith_lsl_imm_v arm8Prog_env_48 -/
def arm8Prog_env_49 : sem_env v :=
  write (implode (lit "arm8_enc_arith_lsl_imm")) arm8_enc_arith_lsl_imm_v arm8Prog_env_48

/- HOL4: arm8Prog_env_50 =
  write_cons «Shifttype_ror» (0,TypeStamp «Shifttype_ror» 72 3)
    (write_cons «Shifttype_asr» (0,TypeStamp «Shifttype_asr» 72 2)
       (write_cons «Shifttype_lsr» (0,TypeStamp «Shifttype_lsr» 72 1)
          (write_cons «Shifttype_lsl» (0,TypeStamp «Shifttype_lsl» 72 0) arm8Prog_env_49))) -/
def arm8Prog_env_50 : sem_env v :=
  write_cons (implode (lit "Shifttype_ror")) (0, TypeStamp (implode (lit "Shifttype_ror")) 72 3)
    (write_cons (implode (lit "Shifttype_asr")) (0, TypeStamp (implode (lit "Shifttype_asr")) 72 2)
      (write_cons (implode (lit "Shifttype_lsr")) (0, TypeStamp (implode (lit "Shifttype_lsr")) 72 1)
        (write_cons (implode (lit "Shifttype_lsl")) (0, TypeStamp (implode (lit "Shifttype_lsl")) 72 0)
          arm8Prog_env_49)))

/- HOL4: shifttype2num_v =
  Closure (merge_env arm8Prog_env_50 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Shifttype_lsl»)) [],Lit (IntLit 0));
        (Pcon (SOME (Short «Shifttype_lsr»)) [],Lit (IntLit 1));
        (Pcon (SOME (Short «Shifttype_asr»)) [],Lit (IntLit 2));
        (Pcon (SOME (Short «Shifttype_ror»)) [],Lit (IntLit 3))]) -/
def shifttype2num_v : v :=
  Closure (merge_env arm8Prog_env_50 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Shifttype_lsl")))) [], Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Shifttype_lsr")))) [], Lit (IntLit (int_of_num 1))),
        (Pcon (some («namespace».Short (implode (lit "Shifttype_asr")))) [], Lit (IntLit (int_of_num 2))),
        (Pcon (some («namespace».Short (implode (lit "Shifttype_ror")))) [], Lit (IntLit (int_of_num 3)))])

/- HOL4: arm8Prog_env_51 = write «shifttype2num» shifttype2num_v arm8Prog_env_50 -/
def arm8Prog_env_51 : sem_env v := write (implode (lit "shifttype2num")) shifttype2num_v arm8Prog_env_50

/- HOL4: arm8_shv_v =
  Closure (merge_env arm8Prog_env_51 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],Con (SOME (Short «Shifttype_lsl»)) []);
        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],Con (SOME (Short «Shifttype_lsr»)) []);
        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],Con (SOME (Short «Shifttype_asr»)) []);
        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],Con (SOME (Short «Shifttype_ror»)) [])]) -/
def arm8_shv_v : v :=
  Closure (merge_env arm8Prog_env_51 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
          Con (some («namespace».Short (implode (lit "Shifttype_lsl")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
          Con (some («namespace».Short (implode (lit "Shifttype_lsr")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
          Con (some («namespace».Short (implode (lit "Shifttype_asr")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
          Con (some («namespace».Short (implode (lit "Shifttype_ror")))) [])])

/- HOL4: arm8Prog_env_52 = write «arm8_shv» arm8_shv_v arm8Prog_env_51 -/
def arm8Prog_env_52 : sem_env v := write (implode (lit "arm8_shv")) arm8_shv_v arm8Prog_env_51

/- HOL4: arm8_enc_arith_ror_reg_v =
  Closure (merge_env arm8Prog_env_52 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App Opapp
                                     [Var (Short «shifttype2num»);
                                      App Opapp [Var (Short «arm8_shv»); Con (SOME (Long «Ast» (Short «Ror»))) []]]];
                                Lit (Word8 6w)]; Lit (Word8 192w)]; Lit (Word8 6w)]; Lit (Word8 2w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                                Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 32w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]; Lit (Word8 192w)];
                    Con (SOME (Short «::»)) [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_ror_reg_v : v :=
  Closure (merge_env arm8Prog_env_52 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "shifttype2num"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "arm8_shv"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ror")))))
                                                  []]]],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 192))],
                            Lit (Word8 (n2w 6))],
                        Lit (Word8 (n2w 2))],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 32))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 192))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 154)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_53 = write «arm8_enc_arith_ror_reg» arm8_enc_arith_ror_reg_v arm8Prog_env_52 -/
def arm8Prog_env_53 : sem_env v :=
  write (implode (lit "arm8_enc_arith_ror_reg")) arm8_enc_arith_ror_reg_v arm8Prog_env_52

/- HOL4: arm8_enc_arith_asr_reg_v =
  Closure (merge_env arm8Prog_env_53 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App Opapp
                                     [Var (Short «shifttype2num»);
                                      App Opapp [Var (Short «arm8_shv»); Con (SOME (Long «Ast» (Short «Asr»))) []]]];
                                Lit (Word8 6w)]; Lit (Word8 192w)]; Lit (Word8 6w)]; Lit (Word8 2w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                                Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 32w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]; Lit (Word8 192w)];
                    Con (SOME (Short «::»)) [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_asr_reg_v : v :=
  Closure (merge_env arm8Prog_env_53 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "shifttype2num"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "arm8_shv"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Asr")))))
                                                  []]]],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 192))],
                            Lit (Word8 (n2w 6))],
                        Lit (Word8 (n2w 2))],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 32))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 192))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 154)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_54 = write «arm8_enc_arith_asr_reg» arm8_enc_arith_asr_reg_v arm8Prog_env_53 -/
def arm8Prog_env_54 : sem_env v :=
  write (implode (lit "arm8_enc_arith_asr_reg")) arm8_enc_arith_asr_reg_v arm8Prog_env_53

/- HOL4: arm8_enc_arith_lsr_reg_v =
  Closure (merge_env arm8Prog_env_54 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App Opapp
                                     [Var (Short «shifttype2num»);
                                      App Opapp [Var (Short «arm8_shv»); Con (SOME (Long «Ast» (Short «Lsr»))) []]]];
                                Lit (Word8 6w)]; Lit (Word8 192w)]; Lit (Word8 6w)]; Lit (Word8 2w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                                Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 32w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]; Lit (Word8 192w)];
                    Con (SOME (Short «::»)) [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_lsr_reg_v : v :=
  Closure (merge_env arm8Prog_env_54 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "shifttype2num"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "arm8_shv"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsr")))))
                                                  []]]],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 192))],
                            Lit (Word8 (n2w 6))],
                        Lit (Word8 (n2w 2))],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 32))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 192))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 154)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_55 = write «arm8_enc_arith_lsr_reg» arm8_enc_arith_lsr_reg_v arm8Prog_env_54 -/
def arm8Prog_env_55 : sem_env v :=
  write (implode (lit "arm8_enc_arith_lsr_reg")) arm8_enc_arith_lsr_reg_v arm8Prog_env_54

/- HOL4: arm8_enc_arith_lsl_reg_v =
  Closure (merge_env arm8Prog_env_55 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App Opapp
                                     [Var (Short «shifttype2num»);
                                      App Opapp [Var (Short «arm8_shv»); Con (SOME (Long «Ast» (Short «Lsl»))) []]]];
                                Lit (Word8 6w)]; Lit (Word8 192w)]; Lit (Word8 6w)]; Lit (Word8 2w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                                Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 32w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]; Lit (Word8 192w)];
                    Con (SOME (Short «::»)) [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_lsl_reg_v : v :=
  Closure (merge_env arm8Prog_env_55 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "shifttype2num"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "arm8_shv"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsl")))))
                                                  []]]],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 192))],
                            Lit (Word8 (n2w 6))],
                        Lit (Word8 (n2w 2))],
                    App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 32))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 192))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 154)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_56 = write «arm8_enc_arith_lsl_reg» arm8_enc_arith_lsl_reg_v arm8Prog_env_55 -/
def arm8Prog_env_56 : sem_env v :=
  write (implode (lit "arm8_enc_arith_lsl_reg")) arm8_enc_arith_lsl_reg_v arm8Prog_env_55

/- HOL4: arm8_enc_arith_add_imm_v =
  Closure (merge_env arm8Prog_env_56 (merge_env arm7Prog_env_79 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Mat
             (If
                (App (Test Equal (WordT W64))
                   [App (Arith And (WordT W64))
                      [Lit (Word64 0xFFFFFFFFFFFFF000w); App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                    Lit (Word64 0w)])
                (Con (SOME (Short «Arm8»))
                   [App (Arith Or (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                          Lit (Word64 10w)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (FromTo (WordT W8) IntT)
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                            Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (FromTo (WordT W8) IntT)
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                            Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                             Lit (Word64 0x9100000000000000w)]]]])
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [Lit (Word64 0xFFFFFFFFFF000FFFw); App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                       Lit (Word64 0w)])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 12w)];
                                   Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 5w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 0x9140000000000000w)]]]])
                   (Con (SOME (Short «Badcode»))
                      [Con (SOME (Short «::»))
                         [Lit (Char #"A");
                          Con (SOME (Short «::»))
                            [Lit (Char #"d");
                             Con (SOME (Short «::»))
                               [Lit (Char #"d");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"S");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"u");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"b");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"I");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"m");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"m");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"d");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"i");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"a");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"t");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
             [(Pcon (SOME (Short «Arm8»)) [Pvar «v1»],
               Con (SOME (Short «::»))
                 [App (Arith (Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                       [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                             [App (Arith And (WordT W64)) [Var (Short «v1»); Lit (Word64 0xFF00000000w)];
                              Lit (Word64 32w)]]]; Lit (Word8 0w)];
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 40w)];
                                       Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                        Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 48w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 56w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Badcode»)) [Pvar «v2»],
               Con (SOME (Short «::»))
                 [Lit (Word8 0w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]))) -/
def arm8_enc_arith_add_imm_v : v :=
  Closure (merge_env arm8Prog_env_56 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Mat
          (If
            (App (ast.Test ast.Equal (WordT W64))
              [App (ast.Arith ast.And (WordT W64))
                  [Lit (Word64 (n2w 18446744073709547520)),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                Lit (Word64 (n2w 0))])
            (Con (some («namespace».Short (implode (lit "Arm8"))))
              [App (ast.Arith ast.Or (WordT W64))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                Lit (Word64 (n2w 4095))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 10))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                      [App (FromTo (WordT W8) IntT)
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v4")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 248))]]],
                                    Lit (Word64 (n2w 3))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 5))],
                        App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                      [App (FromTo (WordT W8) IntT)
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 248))]]],
                                    Lit (Word64 (n2w 3))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 10448351135499550720))]]]])
            (If
              (App (ast.Test ast.Equal (WordT W64))
                [App (ast.Arith ast.And (WordT W64))
                    [Lit (Word64 (n2w 18446744073692778495)),
                      App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                  Lit (Word64 (n2w 0))])
              (Con (some («namespace».Short (implode (lit "Arm8"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                      Lit (Word64 (n2w 12))],
                                  Lit (Word64 (n2w 4095))],
                              Lit (Word64 (n2w 32))],
                          Lit (Word64 (n2w 10))],
                      App (ast.Arith ast.Or (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                            [App (ast.Arith ast.And (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v4")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))]]],
                                      Lit (Word64 (n2w 3))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 5))],
                          App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                            [App (ast.Arith ast.And (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v3")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))]]],
                                      Lit (Word64 (n2w 3))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 10466365534009032704))]]]])
              (Con (some («namespace».Short (implode (lit "Badcode"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 65)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 100)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 100)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 83)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 117)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 98)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 73)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 109)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 109)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 101)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 100)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 105)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 97)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 116)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 101)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]]]]]]]]]]]]]])))
          [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 1095216660480))],
                                  Lit (Word64 (n2w 32))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 40))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 1095216660480))],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (Word64 (n2w 48))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 1095216660480))],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                          Lit (Word64 (n2w 56))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 1095216660480))],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))

/- HOL4: arm8Prog_env_57 = write «arm8_enc_arith_add_imm» arm8_enc_arith_add_imm_v arm8Prog_env_56 -/
def arm8Prog_env_57 : sem_env v :=
  write (implode (lit "arm8_enc_arith_add_imm")) arm8_enc_arith_add_imm_v arm8Prog_env_56

/- HOL4: arm8_enc_arith_sub_imm_v =
  Closure (merge_env arm8Prog_env_57 (merge_env arm7Prog_env_79 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Mat
             (If
                (App (Test Equal (WordT W64))
                   [App (Arith And (WordT W64))
                      [Lit (Word64 0xFFFFFFFFFFFFF000w); App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                    Lit (Word64 0w)])
                (Con (SOME (Short «Arm8»))
                   [App (Arith Or (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                          Lit (Word64 10w)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (FromTo (WordT W8) IntT)
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                            Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (FromTo (WordT W8) IntT)
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                            Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                             Lit (Word64 0xD100000000000000w)]]]])
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [Lit (Word64 0xFFFFFFFFFF000FFFw); App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                       Lit (Word64 0w)])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 12w)];
                                   Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 5w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 0xD140000000000000w)]]]])
                   (Con (SOME (Short «Badcode»))
                      [Con (SOME (Short «::»))
                         [Lit (Char #"A");
                          Con (SOME (Short «::»))
                            [Lit (Char #"d");
                             Con (SOME (Short «::»))
                               [Lit (Char #"d");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"S");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"u");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"b");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"I");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"m");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"m");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"d");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"i");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"a");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"t");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
             [(Pcon (SOME (Short «Arm8»)) [Pvar «v1»],
               Con (SOME (Short «::»))
                 [App (Arith (Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                       [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                             [App (Arith And (WordT W64)) [Var (Short «v1»); Lit (Word64 0xFF00000000w)];
                              Lit (Word64 32w)]]]; Lit (Word8 0w)];
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 40w)];
                                       Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                        Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 48w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 56w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Badcode»)) [Pvar «v2»],
               Con (SOME (Short «::»))
                 [Lit (Word8 0w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]))) -/
def arm8_enc_arith_sub_imm_v : v :=
  Closure (merge_env arm8Prog_env_57 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Mat
          (If
            (App (ast.Test ast.Equal (WordT W64))
              [App (ast.Arith ast.And (WordT W64))
                  [Lit (Word64 (n2w 18446744073709547520)),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                Lit (Word64 (n2w 0))])
            (Con (some («namespace».Short (implode (lit "Arm8"))))
              [App (ast.Arith ast.Or (WordT W64))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                Lit (Word64 (n2w 4095))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 10))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                      [App (FromTo (WordT W8) IntT)
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v4")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 248))]]],
                                    Lit (Word64 (n2w 3))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 5))],
                        App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                      [App (FromTo (WordT W8) IntT)
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 248))]]],
                                    Lit (Word64 (n2w 3))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 15060037153926938624))]]]])
            (If
              (App (ast.Test ast.Equal (WordT W64))
                [App (ast.Arith ast.And (WordT W64))
                    [Lit (Word64 (n2w 18446744073692778495)),
                      App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                  Lit (Word64 (n2w 0))])
              (Con (some («namespace».Short (implode (lit "Arm8"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                      Lit (Word64 (n2w 12))],
                                  Lit (Word64 (n2w 4095))],
                              Lit (Word64 (n2w 32))],
                          Lit (Word64 (n2w 10))],
                      App (ast.Arith ast.Or (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                            [App (ast.Arith ast.And (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v4")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))]]],
                                      Lit (Word64 (n2w 3))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 5))],
                          App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                            [App (ast.Arith ast.And (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v3")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))]]],
                                      Lit (Word64 (n2w 3))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 15078051552436420608))]]]])
              (Con (some («namespace».Short (implode (lit "Badcode"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 65)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 100)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 100)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 83)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 117)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 98)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 73)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 109)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 109)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 101)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 100)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 105)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 97)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 116)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 101)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]]]]]]]]]]]]]])))
          [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 1095216660480))],
                                  Lit (Word64 (n2w 32))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 40))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 1095216660480))],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (Word64 (n2w 48))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 1095216660480))],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                          Lit (Word64 (n2w 56))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 1095216660480))],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))

/- HOL4: arm8Prog_env_58 = write «arm8_enc_arith_sub_imm» arm8_enc_arith_sub_imm_v arm8Prog_env_57 -/
def arm8Prog_env_58 : sem_env v :=
  write (implode (lit "arm8_enc_arith_sub_imm")) arm8_enc_arith_sub_imm_v arm8Prog_env_57

/- HOL4: arm8_enc_arith_and_imm_v =
  Closure (merge_env arm8Prog_env_58 (merge_env arm7Prog_env_79 init_env)) «v9»
    (Fun «v10»
       (Fun «v8»
          (Mat
             (Mat (App Opapp [Var (Short «encodebitmask»); App (FromTo IntT (WordT W64)) [Var (Short «v8»)]])
                [(Pcon (SOME (Short «None»)) [],
                  Con (SOME (Short «Badcode»))
                    [Con (SOME (Short «::»))
                       [Lit (Char #"L");
                        Con (SOME (Short «::»))
                          [Lit (Char #"o");
                           Con (SOME (Short «::»))
                             [Lit (Char #"g");
                              Con (SOME (Short «::»))
                                [Lit (Char #"i");
                                 Con (SOME (Short «::»))
                                   [Lit (Char #"c");
                                    Con (SOME (Short «::»))
                                      [Lit (Char #"a");
                                       Con (SOME (Short «::»))
                                         [Lit (Char #"l");
                                          Con (SOME (Short «::»))
                                            [Lit (Char #"I");
                                             Con (SOME (Short «::»))
                                               [Lit (Char #"m");
                                                Con (SOME (Short «::»))
                                                  [Lit (Char #"m");
                                                   Con (SOME (Short «::»))
                                                     [Lit (Char #"e");
                                                      Con (SOME (Short «::»))
                                                        [Lit (Char #"d");
                                                         Con (SOME (Short «::»))
                                                           [Lit (Char #"i");
                                                            Con (SOME (Short «::»))
                                                              [Lit (Char #"a");
                                                               Con (SOME (Short «::»))
                                                                 [Lit (Char #"t");
                                                                  Con (SOME (Short «::»))
                                                                    [Lit (Char #"e");
                                                                     Con (SOME (Short «::»))
                                                                       [Lit (Char #"6");
                                                                        Con (SOME (Short «::»))
                                                                          [Lit (Char #"4"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                  Mat (Var (Short «v5»))
                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                      Mat (Var (Short «v3»))
                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                          Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8)) [Var (Short «v1»); Lit (Word8 252w)]]];
                                         Lit (Word64 2w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8)) [Var (Short «v2»); Lit (Word8 252w)]]];
                                            Lit (Word64 2w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v10»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)];
                                      App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                       [App (Arith And (WordT W8)) [Var (Short «v4»); Lit (Word8 128w)]]];
                                                  Lit (Word64 7w)]; Lit (Word64 32w)]; Lit (Word64 22w)];
                                         App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v9»)];
                                                              Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                               Lit (Word64 32w)]; Lit (Word64 0x9200000000000000w)]]]]]])])])])
             [(Pcon (SOME (Short «Arm8»)) [Pvar «v6»],
               Con (SOME (Short «::»))
                 [App (Arith (Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                       [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                             [App (Arith And (WordT W64)) [Var (Short «v6»); Lit (Word64 0xFF00000000w)];
                              Lit (Word64 32w)]]]; Lit (Word8 0w)];
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v6»); Lit (Word64 40w)];
                                       Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                        Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v6»); Lit (Word64 48w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v6»); Lit (Word64 56w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Badcode»)) [Pvar «v7»],
               Con (SOME (Short «::»))
                 [Lit (Word8 0w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]))) -/
def arm8_enc_arith_and_imm_v : v :=
  Closure (merge_env arm8Prog_env_58 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v8"))
        (Mat
          (Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "encodebitmask"))),
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v8")))]])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "Badcode"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 76)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 111)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 103)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 105)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 99)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 97)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 108)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 73)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 109)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 109)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 101)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 100)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 105)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 97)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 116)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 101)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 54)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 52)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]]]]]]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "Arm8"))))
                              [App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [App (FromTo (WordT W8) IntT)
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word8 (n2w 252))]]],
                                                Lit (Word64 (n2w 2))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 16))],
                                    App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                                Lit (Word8 (n2w 252))]]],
                                                    Lit (Word64 (n2w 2))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 10))],
                                        App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v10")))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 248))]]],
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
                                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                                        Lit (Word8 (n2w 128))]]],
                                                            Lit (Word64 (n2w 7))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 22))],
                                                App (ast.Arith ast.Or (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [App (FromTo (WordT W8) IntT)
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v9")))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 248))]]],
                                                            Lit (Word64 (n2w 3))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 10520408729537478656))]]]]]])])])])
          [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v6"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Ident («namespace».Short (implode (lit "v6"))), Lit (Word64 (n2w 1095216660480))],
                                  Lit (Word64 (n2w 32))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v6"))), Lit (Word64 (n2w 40))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 1095216660480))],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                      Lit (Word64 (n2w 48))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 1095216660480))],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v6"))),
                                                          Lit (Word64 (n2w 56))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 1095216660480))],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v7"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))

/- HOL4: arm8Prog_env_59 = write «arm8_enc_arith_and_imm» arm8_enc_arith_and_imm_v arm8Prog_env_58 -/
def arm8Prog_env_59 : sem_env v :=
  write (implode (lit "arm8_enc_arith_and_imm")) arm8_enc_arith_and_imm_v arm8Prog_env_58

/- HOL4: arm8_enc_arith_or_imm_v =
  Closure (merge_env arm8Prog_env_59 (merge_env arm7Prog_env_79 init_env)) «v9»
    (Fun «v10»
       (Fun «v8»
          (Mat
             (Mat (App Opapp [Var (Short «encodebitmask»); App (FromTo IntT (WordT W64)) [Var (Short «v8»)]])
                [(Pcon (SOME (Short «None»)) [],
                  Con (SOME (Short «Badcode»))
                    [Con (SOME (Short «::»))
                       [Lit (Char #"L");
                        Con (SOME (Short «::»))
                          [Lit (Char #"o");
                           Con (SOME (Short «::»))
                             [Lit (Char #"g");
                              Con (SOME (Short «::»))
                                [Lit (Char #"i");
                                 Con (SOME (Short «::»))
                                   [Lit (Char #"c");
                                    Con (SOME (Short «::»))
                                      [Lit (Char #"a");
                                       Con (SOME (Short «::»))
                                         [Lit (Char #"l");
                                          Con (SOME (Short «::»))
                                            [Lit (Char #"I");
                                             Con (SOME (Short «::»))
                                               [Lit (Char #"m");
                                                Con (SOME (Short «::»))
                                                  [Lit (Char #"m");
                                                   Con (SOME (Short «::»))
                                                     [Lit (Char #"e");
                                                      Con (SOME (Short «::»))
                                                        [Lit (Char #"d");
                                                         Con (SOME (Short «::»))
                                                           [Lit (Char #"i");
                                                            Con (SOME (Short «::»))
                                                              [Lit (Char #"a");
                                                               Con (SOME (Short «::»))
                                                                 [Lit (Char #"t");
                                                                  Con (SOME (Short «::»))
                                                                    [Lit (Char #"e");
                                                                     Con (SOME (Short «::»))
                                                                       [Lit (Char #"6");
                                                                        Con (SOME (Short «::»))
                                                                          [Lit (Char #"4"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                  Mat (Var (Short «v5»))
                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                      Mat (Var (Short «v3»))
                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                          Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8)) [Var (Short «v1»); Lit (Word8 252w)]]];
                                         Lit (Word64 2w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8)) [Var (Short «v2»); Lit (Word8 252w)]]];
                                            Lit (Word64 2w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v10»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)];
                                      App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                       [App (Arith And (WordT W8)) [Var (Short «v4»); Lit (Word8 128w)]]];
                                                  Lit (Word64 7w)]; Lit (Word64 32w)]; Lit (Word64 22w)];
                                         App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v9»)];
                                                              Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xB200000000000000w)]]]]]])])])])
             [(Pcon (SOME (Short «Arm8»)) [Pvar «v6»],
               Con (SOME (Short «::»))
                 [App (Arith (Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                       [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                             [App (Arith And (WordT W64)) [Var (Short «v6»); Lit (Word64 0xFF00000000w)];
                              Lit (Word64 32w)]]]; Lit (Word8 0w)];
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v6»); Lit (Word64 40w)];
                                       Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                        Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v6»); Lit (Word64 48w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v6»); Lit (Word64 56w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Badcode»)) [Pvar «v7»],
               Con (SOME (Short «::»))
                 [Lit (Word8 0w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]))) -/
def arm8_enc_arith_or_imm_v : v :=
  Closure (merge_env arm8Prog_env_59 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v8"))
        (Mat
          (Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "encodebitmask"))),
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v8")))]])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "Badcode"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 76)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 111)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 103)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 105)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 99)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 97)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 108)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 73)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 109)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 109)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 101)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 100)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 105)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 97)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 116)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 101)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 54)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 52)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]]]]]]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "Arm8"))))
                              [App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [App (FromTo (WordT W8) IntT)
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word8 (n2w 252))]]],
                                                Lit (Word64 (n2w 2))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 16))],
                                    App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                                Lit (Word8 (n2w 252))]]],
                                                    Lit (Word64 (n2w 2))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 10))],
                                        App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v10")))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 248))]]],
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
                                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                                        Lit (Word8 (n2w 128))]]],
                                                            Lit (Word64 (n2w 7))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 22))],
                                                App (ast.Arith ast.Or (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [App (FromTo (WordT W8) IntT)
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v9")))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 248))]]],
                                                            Lit (Word64 (n2w 3))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 12826251738751172608))]]]]]])])])])
          [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v6"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Ident («namespace».Short (implode (lit "v6"))), Lit (Word64 (n2w 1095216660480))],
                                  Lit (Word64 (n2w 32))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v6"))), Lit (Word64 (n2w 40))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 1095216660480))],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                      Lit (Word64 (n2w 48))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 1095216660480))],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v6"))),
                                                          Lit (Word64 (n2w 56))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 1095216660480))],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v7"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))

/- HOL4: arm8Prog_env_60 = write «arm8_enc_arith_or_imm» arm8_enc_arith_or_imm_v arm8Prog_env_59 -/
def arm8Prog_env_60 : sem_env v :=
  write (implode (lit "arm8_enc_arith_or_imm")) arm8_enc_arith_or_imm_v arm8Prog_env_59

/- HOL4: arm8_enc_arith_xor_imm_v =
  Closure (merge_env arm8Prog_env_60 (merge_env arm7Prog_env_79 init_env)) «v9»
    (Fun «v10»
       (Fun «v8»
          (Mat
             (If (App (Test Equal IntT) [Var (Short «v8»); Lit (IntLit (-1))])
                (Con (SOME (Short «Arm8»))
                   [App (Arith Or (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64))
                                  [App (FromTo (WordT W8) IntT)
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v10»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64))
                                  [App (FromTo (WordT W8) IntT)
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v9»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                          Lit (Word64 0xAA2003E000000000w)]]])
                (Mat (App Opapp [Var (Short «encodebitmask»); App (FromTo IntT (WordT W64)) [Var (Short «v8»)]])
                   [(Pcon (SOME (Short «None»)) [],
                     Con (SOME (Short «Badcode»))
                       [Con (SOME (Short «::»))
                          [Lit (Char #"L");
                           Con (SOME (Short «::»))
                             [Lit (Char #"o");
                              Con (SOME (Short «::»))
                                [Lit (Char #"g");
                                 Con (SOME (Short «::»))
                                   [Lit (Char #"i");
                                    Con (SOME (Short «::»))
                                      [Lit (Char #"c");
                                       Con (SOME (Short «::»))
                                         [Lit (Char #"a");
                                          Con (SOME (Short «::»))
                                            [Lit (Char #"l");
                                             Con (SOME (Short «::»))
                                               [Lit (Char #"I");
                                                Con (SOME (Short «::»))
                                                  [Lit (Char #"m");
                                                   Con (SOME (Short «::»))
                                                     [Lit (Char #"m");
                                                      Con (SOME (Short «::»))
                                                        [Lit (Char #"e");
                                                         Con (SOME (Short «::»))
                                                           [Lit (Char #"d");
                                                            Con (SOME (Short «::»))
                                                              [Lit (Char #"i");
                                                               Con (SOME (Short «::»))
                                                                 [Lit (Char #"a");
                                                                  Con (SOME (Short «::»))
                                                                    [Lit (Char #"t");
                                                                     Con (SOME (Short «::»))
                                                                       [Lit (Char #"e");
                                                                        Con (SOME (Short «::»))
                                                                          [Lit (Char #"6");
                                                                           Con (SOME (Short «::»))
                                                                             [Lit (Char #"4");
                                                                              Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]);
                    (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                     Mat (Var (Short «v5»))
                       [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                         Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8)) [Var (Short «v1»); Lit (Word8 252w)]]];
                                            Lit (Word64 2w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8)) [Var (Short «v2»); Lit (Word8 252w)]]];
                                               Lit (Word64 2w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                      App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v10»)];
                                                              Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                               Lit (Word64 32w)]; Lit (Word64 5w)];
                                         App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (FromTo (WordT W8) IntT)
                                                          [App (Arith And (WordT W8))
                                                             [Var (Short «v4»); Lit (Word8 128w)]]]; Lit (Word64 7w)];
                                                  Lit (Word64 32w)]; Lit (Word64 22w)];
                                            App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (FromTo (WordT W8) IntT)
                                                          [App (Arith And (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v9»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                                  Lit (Word64 32w)]; Lit (Word64 0xD200000000000000w)]]]]]])])])]))
             [(Pcon (SOME (Short «Arm8»)) [Pvar «v6»],
               Con (SOME (Short «::»))
                 [App (Arith (Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                       [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                             [App (Arith And (WordT W64)) [Var (Short «v6»); Lit (Word64 0xFF00000000w)];
                              Lit (Word64 32w)]]]; Lit (Word8 0w)];
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v6»); Lit (Word64 40w)];
                                       Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                        Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v6»); Lit (Word64 48w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v6»); Lit (Word64 56w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Badcode»)) [Pvar «v7»],
               Con (SOME (Short «::»))
                 [Lit (Word8 0w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]))) -/
def arm8_enc_arith_xor_imm_v : v :=
  Closure (merge_env arm8Prog_env_60 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v8"))
        (Mat
          (If
            (App (ast.Test ast.Equal IntT)
              [Ident («namespace».Short (implode (lit "v8"))), Lit (IntLit (-int_of_num 1))])
            (Con (some («namespace».Short (implode (lit "Arm8"))))
              [App (ast.Arith ast.Or (WordT W64))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64))
                                  [App (FromTo (WordT W8) IntT)
                                      [App (ast.Arith ast.And (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v10")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 248))]]],
                                Lit (Word64 (n2w 3))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 16))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64))
                                  [App (FromTo (WordT W8) IntT)
                                      [App (ast.Arith ast.And (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v9")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 248))]]],
                                Lit (Word64 (n2w 3))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 12258802446310047744))]]])
            (Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "encodebitmask"))),
                  App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v8")))]])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "Badcode"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 76)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 111)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 103)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 105)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 99)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 97)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 108)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 73)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 109)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 109)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 101)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 100)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 105)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 97)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (ast.Char (CHR 116)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (ast.Char (CHR 101)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (ast.Char (CHR 54)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (ast.Char (CHR 52)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]]]]]]]]]]]]]]]]]]]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "Arm8"))))
                                [App (ast.Arith ast.Or (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1"))),
                                                              Lit (Word8 (n2w 252))]]],
                                                  Lit (Word64 (n2w 2))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 16))],
                                      App (ast.Arith ast.Or (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [App (FromTo (WordT W8) IntT)
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                                  Lit (Word8 (n2w 252))]]],
                                                      Lit (Word64 (n2w 2))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 10))],
                                          App (ast.Arith ast.Or (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [App (FromTo (WordT W8) IntT)
                                                                [App (ast.Arith ast.And (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v10")))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 248))]]],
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
                                                                        [Ident («namespace».Short (implode (lit "v4"))),
                                                                          Lit (Word8 (n2w 128))]]],
                                                              Lit (Word64 (n2w 7))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 22))],
                                                  App (ast.Arith ast.Or (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (FromTo IntT (WordT W64))
                                                                [App (FromTo (WordT W8) IntT)
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v9")))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 248))]]],
                                                              Lit (Word64 (n2w 3))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 15132094747964866560))]]]]]])])])]))
          [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v6"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Ident («namespace».Short (implode (lit "v6"))), Lit (Word64 (n2w 1095216660480))],
                                  Lit (Word64 (n2w 32))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v6"))), Lit (Word64 (n2w 40))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 1095216660480))],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                      Lit (Word64 (n2w 48))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 1095216660480))],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v6"))),
                                                          Lit (Word64 (n2w 56))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 1095216660480))],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v7"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))

/- HOL4: arm8Prog_env_61 = write «arm8_enc_arith_xor_imm» arm8_enc_arith_xor_imm_v arm8Prog_env_60 -/
def arm8Prog_env_61 : sem_env v :=
  write (implode (lit "arm8_enc_arith_xor_imm")) arm8_enc_arith_xor_imm_v arm8Prog_env_60

/- HOL4: arm8_enc_arith_add_reg_v =
  Closure (merge_env arm8Prog_env_61 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)]; Con (SOME (Short «::»)) [Lit (Word8 139w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_add_reg_v : v :=
  Closure (merge_env arm8Prog_env_61 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
                        Lit (Word8 (n2w 3))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 139)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_62 = write «arm8_enc_arith_add_reg» arm8_enc_arith_add_reg_v arm8Prog_env_61 -/
def arm8Prog_env_62 : sem_env v :=
  write (implode (lit "arm8_enc_arith_add_reg")) arm8_enc_arith_add_reg_v arm8Prog_env_61

/- HOL4: arm8_enc_arith_sub_reg_v =
  Closure (merge_env arm8Prog_env_62 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)]; Con (SOME (Short «::»)) [Lit (Word8 203w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_sub_reg_v : v :=
  Closure (merge_env arm8Prog_env_62 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
                        Lit (Word8 (n2w 3))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 203)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_63 = write «arm8_enc_arith_sub_reg» arm8_enc_arith_sub_reg_v arm8Prog_env_62 -/
def arm8Prog_env_63 : sem_env v :=
  write (implode (lit "arm8_enc_arith_sub_reg")) arm8_enc_arith_sub_reg_v arm8Prog_env_62

/- HOL4: arm8_enc_arith_and_reg_v =
  Closure (merge_env arm8Prog_env_63 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)]; Con (SOME (Short «::»)) [Lit (Word8 138w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_and_reg_v : v :=
  Closure (merge_env arm8Prog_env_63 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
                        Lit (Word8 (n2w 3))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 138)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_64 = write «arm8_enc_arith_and_reg» arm8_enc_arith_and_reg_v arm8Prog_env_63 -/
def arm8Prog_env_64 : sem_env v :=
  write (implode (lit "arm8_enc_arith_and_reg")) arm8_enc_arith_and_reg_v arm8Prog_env_63

/- HOL4: arm8_enc_arith_or_reg_v =
  Closure (merge_env arm8Prog_env_64 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)]; Con (SOME (Short «::»)) [Lit (Word8 170w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_or_reg_v : v :=
  Closure (merge_env arm8Prog_env_64 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
                        Lit (Word8 (n2w 3))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 170)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_65 = write «arm8_enc_arith_or_reg» arm8_enc_arith_or_reg_v arm8Prog_env_64 -/
def arm8Prog_env_65 : sem_env v :=
  write (implode (lit "arm8_enc_arith_or_reg")) arm8_enc_arith_or_reg_v arm8Prog_env_64

/- HOL4: arm8_enc_arith_xor_reg_v =
  Closure (merge_env arm8Prog_env_65 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)]; Con (SOME (Short «::»)) [Lit (Word8 202w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm8_enc_arith_xor_reg_v : v :=
  Closure (merge_env arm8Prog_env_65 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
                        Lit (Word8 (n2w 3))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 202)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm8Prog_env_66 = write «arm8_enc_arith_xor_reg» arm8_enc_arith_xor_reg_v arm8Prog_env_65 -/
def arm8Prog_env_66 : sem_env v :=
  write (implode (lit "arm8_enc_arith_xor_reg")) arm8_enc_arith_xor_reg_v arm8Prog_env_65

/- HOL4: arm8_enc_v =
  Closure (merge_env arm8Prog_env_66 (merge_env arm7Prog_env_79 init_env)) «v110»
    (Mat (Var (Short «v110»))
       [(Pcon (SOME (Short «Inst»)) [Pvar «v98»],
         Mat (Var (Short «v98»))
           [(Pcon (SOME (Short «Skip»)) [],Var (Short «arm8_enc_skip»));
            (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
             App Opapp [App Opapp [Var (Short «arm8_enc_const»); Var (Short «v2»)]; Var (Short «v1»)]);
            (Pcon (SOME (Short «Arith»)) [Pvar «v49»],
             Mat (Var (Short «v49»))
               [(Pcon (SOME (Short «Binop»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
                 Mat (Var (Short «v5»))
                   [(Pcon (SOME (Short «Reg_1»)) [Pvar «v3»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «Add»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_add_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «Sub»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_sub_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «And»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_and_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «Or»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_or_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «Xor»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_xor_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)])]);
                    (Pcon (SOME (Short «Imm_1»)) [Pvar «v4»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «Add»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_add_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «Sub»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_sub_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «And»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_and_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «Or»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_or_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)]);
                        (Pcon (SOME (Short «Xor»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_xor_imm»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v4»)])])]);
                (Pcon (SOME (Short «Shift_1»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «Reg_1»)) [Pvar «v9»],
                     Mat (Var (Short «v14»))
                       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_lsl_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_lsr_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_asr_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_ror_reg»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v9»)])]);
                    (Pcon (SOME (Short «Imm_1»)) [Pvar «v10»],
                     Mat (Var (Short «v14»))
                       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_lsl_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_lsr_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_asr_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «arm8_enc_arith_ror_imm»); Var (Short «v13»)]; Var (Short «v12»)];
                            Var (Short «v10»)])])]);
                (Pcon (SOME (Short «Div_1»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «arm8_enc_arith_div»); Var (Short «v17»)]; Var (Short «v16»)];
                    Var (Short «v15»)]);
                (Pcon (SOME (Short «Longmul»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «arm8_enc_arith_longmul»); Var (Short «v21»)]; Var (Short «v20»)];
                       Var (Short «v19»)]; Var (Short «v18»)]);
                (Pcon (SOME (Short «Longdiv»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                 Var (Short «arm8_enc_skip»));
                (Pcon (SOME (Short «Addcarry»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «arm8_enc_arith_addcarry»); Var (Short «v30»)]; Var (Short «v29»)];
                       Var (Short «v28»)]; Var (Short «v27»)]);
                (Pcon (SOME (Short «Addoverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «arm8_enc_arith_addoverflow»); Var (Short «v34»)]; Var (Short «v33»)];
                       Var (Short «v32»)]; Var (Short «v31»)]);
                (Pcon (SOME (Short «Suboverflow»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «arm8_enc_arith_suboverflow»); Var (Short «v38»)]; Var (Short «v37»)];
                       Var (Short «v36»)]; Var (Short «v35»)]);
                (Pcon (SOME (Short «Imul»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v41»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)]; Lit (Word8 26w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v41»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 124w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v40»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 64w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 155w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v41»)]; Lit (Word8 3w)];
                                            Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                   App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v42»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]; Lit (Word8 3w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v41»)]; Lit (Word8 3w)];
                                                  Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                                      Lit (Word8 124w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v40»)]; Lit (Word8 3w)];
                                            Lit (Word8 248w)]; Lit (Word8 3w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 155w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 95w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 255w);
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v42»)];
                                                              Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                                     Lit (Word8 128w)];
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 235w);
                                                     Con (SOME (Short «::»))
                                                       [App (Arith Or (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith And (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v39»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                                           Lit (Word8 224w)];
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 7w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 159w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Idiv»)) [Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»],
                 If
                   (Log Orelse (App (Test Equal IntT) [Var (Short «v48»); Var (Short «v46»)])
                      (App (Test Equal IntT) [Var (Short «v48»); Var (Short «v45»)]))
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v46»)]; Lit (Word8 3w)];
                                   Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]; Lit (Word8 26w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v46»)]; Lit (Word8 3w)];
                                         Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                             Lit (Word8 12w)];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v45»)]; Lit (Word8 3w)];
                                      Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 192w)];
                             Con (SOME (Short «::»))
                               [Lit (Word8 154w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v47»)]; Lit (Word8 3w)];
                                            Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 64w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v46»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 2w)]; Lit (Word8 131w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v45»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]; Lit (Word8 3w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 155w);
                                            Mat
                                              (Con (SOME (Short «Arm8»))
                                                 [App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT)
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v48»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 248w)]]];
                                                           Lit (Word64 3w)]; Lit (Word64 32w)];
                                                     Lit (Word64 0xAA1A03E000000000w)]])
                                              [(Pcon (SOME (Short «Arm8»)) [Pvar «v43»],
                                                Con (SOME (Short «::»))
                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                     [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                           [App (Arith (Shift Lsr) (WordT W64))
                                                              [App (Arith And (WordT W64))
                                                                 [Var (Short «v43»); Lit (Word64 0xFF00000000w)];
                                                               Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                                   Con (SOME (Short «::»))
                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                           [App (FromTo (WordT W64) IntT)
                                                              [App (Arith (Shift Lsr) (WordT W64))
                                                                 [App (Arith And (WordT W64))
                                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                                          [Var (Short «v43»); Lit (Word64 40w)];
                                                                        Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)];
                                                                  Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                                      Con (SOME (Short «::»))
                                                        [App (Arith (Shift Lsl) (WordT W8))
                                                           [App (FromTo IntT (WordT W8))
                                                              [App (FromTo (WordT W64) IntT)
                                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                                    [App (Arith And (WordT W64))
                                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                                             [Var (Short «v43»); Lit (Word64 48w)];
                                                                           Lit (Word64 32w)];
                                                                        Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                                            Lit (Word8 0w)];
                                                         Con (SOME (Short «::»))
                                                           [App (Arith (Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                 [App (FromTo (WordT W64) IntT)
                                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                                       [App (Arith And (WordT W64))
                                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                                [Var (Short «v43»); Lit (Word64 56w)];
                                                                              Lit (Word64 32w)];
                                                                           Lit (Word64 0xFF00000000w)];
                                                                        Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                                            Con (SOME (Short «[]»)) []]]]]);
                                               (Pcon (SOME (Short «Badcode»)) [Pvar «v44»],
                                                Con (SOME (Short «::»))
                                                  [Lit (Word8 0w);
                                                   Con (SOME (Short «::»))
                                                     [Lit (Word8 0w);
                                                      Con (SOME (Short «::»))
                                                        [Lit (Word8 0w);
                                                         Con (SOME (Short «::»))
                                                           [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]]]]]])
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v46»)]; Lit (Word8 3w)];
                                   Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v48»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v46»)]; Lit (Word8 3w)];
                                         Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                             Lit (Word8 12w)];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v45»)]; Lit (Word8 3w)];
                                      Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 192w)];
                             Con (SOME (Short «::»))
                               [Lit (Word8 154w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v48»)]; Lit (Word8 3w)];
                                               Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                      App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v47»)]; Lit (Word8 3w)];
                                            Lit (Word8 248w)]; Lit (Word8 3w)]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v46»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 2w)];
                                         App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v48»)];
                                                           Lit (Word8 3w)]; Lit (Word8 6w)]; Lit (Word8 3w)];
                                                  Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 128w)]];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v45»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]; Lit (Word8 3w)];
                                         Con (SOME (Short «::»)) [Lit (Word8 155w); Con (SOME (Short «[]»)) []]]]]]]]]))]);
            (Pcon (SOME (Short «Mem»)) [Pvar «v54»; Pvar «v53»; Pvar «v52»],
             Mat (Var (Short «v52»))
               [(Pcon (SOME (Short «Addr»)) [Pvar «v51»; Pvar «v50»],
                 Mat (Var (Short «v54»))
                   [(Pcon (SOME (Short «Load»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm8_enc_mem_load»); Var (Short «v53»)]; Var (Short «v51»)];
                        Var (Short «v50»)]);
                    (Pcon (SOME (Short «Load8»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm8_enc_mem_load8»); Var (Short «v53»)]; Var (Short «v51»)];
                        Var (Short «v50»)]);
                    (Pcon (SOME (Short «Load16»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm8_enc_mem_load16»); Var (Short «v53»)]; Var (Short «v51»)];
                        Var (Short «v50»)]);
                    (Pcon (SOME (Short «Load32»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm8_enc_mem_load32»); Var (Short «v53»)]; Var (Short «v51»)];
                        Var (Short «v50»)]);
                    (Pcon (SOME (Short «Store»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm8_enc_mem_store»); Var (Short «v53»)]; Var (Short «v51»)];
                        Var (Short «v50»)]);
                    (Pcon (SOME (Short «Store8»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm8_enc_mem_store8»); Var (Short «v53»)]; Var (Short «v51»)];
                        Var (Short «v50»)]);
                    (Pcon (SOME (Short «Store16»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm8_enc_mem_store16»); Var (Short «v53»)]; Var (Short «v51»)];
                        Var (Short «v50»)]);
                    (Pcon (SOME (Short «Store32»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «arm8_enc_mem_store32»); Var (Short «v53»)]; Var (Short «v51»)];
                        Var (Short «v50»)])])]);
            (Pcon (SOME (Short «Fp»)) [Pvar «v97»],
             Mat (Var (Short «v97»))
               [(Pcon (SOME (Short «Fpless»)) [Pvar «v57»; Pvar «v56»; Pvar «v55»],
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v56»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                          Lit (Word8 3w)]; Lit (Word8 5w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v56»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 32w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v55»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 30w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v57»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 224w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 87w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 159w);
                                      Con (SOME (Short «::»)) [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]]]]]);
                (Pcon (SOME (Short «Fplessequal»)) [Pvar «v60»; Pvar «v59»; Pvar «v58»],
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v59»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                          Lit (Word8 3w)]; Lit (Word8 5w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v59»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 32w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v58»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 30w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v60»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 224w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 135w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 159w);
                                      Con (SOME (Short «::»)) [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]]]]]);
                (Pcon (SOME (Short «Fpequal»)) [Pvar «v63»; Pvar «v62»; Pvar «v61»],
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v62»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                          Lit (Word8 3w)]; Lit (Word8 5w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v62»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 32w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v61»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 30w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v63»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 224w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 23w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 159w);
                                      Con (SOME (Short «::»)) [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]]]]]);
                (Pcon (SOME (Short «Fpabs»)) [Pvar «v65»; Pvar «v64»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v64»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v65»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v64»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 192w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 96w); Con (SOME (Short «::»)) [Lit (Word8 30w); Con (SOME (Short «[]»)) []]]]]);
                (Pcon (SOME (Short «Fpneg»)) [Pvar «v67»; Pvar «v66»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v66»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v67»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v66»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 97w); Con (SOME (Short «::»)) [Lit (Word8 30w); Con (SOME (Short «[]»)) []]]]]);
                (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v69»; Pvar «v68»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v68»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v69»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v68»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 192w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 97w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 30w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v69»)]; Lit (Word8 3w)];
                                         Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v69»)]; Lit (Word8 3w)];
                                                  Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                                      Lit (Word8 32w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v69»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 30w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 103w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 84w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 26w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 0w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 128w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 146w);
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v69»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 64w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 3w);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 103w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 158w);
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Fpadd»)) [Pvar «v72»; Pvar «v71»; Pvar «v70»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v71»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v72»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v71»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 40w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v70»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 30w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v72»)]; Lit (Word8 3w)];
                                         Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v72»)]; Lit (Word8 3w)];
                                                  Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                                      Lit (Word8 32w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v72»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 30w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 103w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 84w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 26w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 0w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 128w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 146w);
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v72»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 64w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 3w);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 103w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 158w);
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Fpsub»)) [Pvar «v75»; Pvar «v74»; Pvar «v73»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v74»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v75»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v74»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 56w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v73»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 30w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v75»)]; Lit (Word8 3w)];
                                         Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v75»)]; Lit (Word8 3w)];
                                                  Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                                      Lit (Word8 32w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v75»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 30w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 103w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 84w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 26w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 0w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 128w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 146w);
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v75»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 64w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 3w);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 103w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 158w);
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Fpmul»)) [Pvar «v78»; Pvar «v77»; Pvar «v76»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v77»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v78»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v77»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 8w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v76»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 30w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v78»)]; Lit (Word8 3w)];
                                         Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v78»)]; Lit (Word8 3w)];
                                                  Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                                      Lit (Word8 32w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v78»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 30w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 103w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 84w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 26w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 0w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 128w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 146w);
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v78»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 64w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 3w);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 103w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 158w);
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Fpdiv»)) [Pvar «v81»; Pvar «v80»; Pvar «v79»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v80»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v81»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v80»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 24w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v79»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 30w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v81»)]; Lit (Word8 3w)];
                                         Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v81»)]; Lit (Word8 3w)];
                                                  Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                                      Lit (Word8 32w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v81»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 30w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 103w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 84w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 26w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 0w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 128w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 146w);
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v81»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 64w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 3w);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 103w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 158w);
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Fpfma»)) [Pvar «v84»; Pvar «v83»; Pvar «v82»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v83»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v84»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v84»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 2w)];
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v83»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v82»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 64w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 31w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v84»)]; Lit (Word8 3w)];
                                         Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v84»)]; Lit (Word8 3w)];
                                                  Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                                      Lit (Word8 32w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v84»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 96w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 30w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 103w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 84w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 26w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 0w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 128w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 146w);
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v84»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 64w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 3w);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 103w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 158w);
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]);
                (Pcon (SOME (Short «Fpmov»)) [Pvar «v86»; Pvar «v85»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v85»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v86»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v85»)]; Lit (Word8 3w)];
                                      Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                          Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 96w); Con (SOME (Short «::»)) [Lit (Word8 30w); Con (SOME (Short «[]»)) []]]]]);
                (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v89»; Pvar «v88»; Pvar «v87»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v87»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v89»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v87»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                                Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 102w); Con (SOME (Short «::»)) [Lit (Word8 158w); Con (SOME (Short «[]»)) []]]]]);
                (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v92»; Pvar «v91»; Pvar «v90»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v91»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v92»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v91»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                                Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 103w); Con (SOME (Short «::»)) [Lit (Word8 158w); Con (SOME (Short «[]»)) []]]]]);
                (Pcon (SOME (Short «Fptoint»)) [Pvar «v94»; Pvar «v93»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v93»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)]; Lit (Word8 26w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v93»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                                Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 96w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 30w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v94»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 64w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 3w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 39w);
                                      Con (SOME (Short «::»)) [Lit (Word8 30w); Con (SOME (Short «[]»)) []]]]]]]]]);
                (Pcon (SOME (Short «Fpfromint»)) [Pvar «v96»; Pvar «v95»],
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v95»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                             Lit (Word8 3w)]; Lit (Word8 5w)]; Lit (Word8 26w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v95»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                                Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 38w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 30w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v96»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 64w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 3w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 98w);
                                      Con (SOME (Short «::»)) [Lit (Word8 30w); Con (SOME (Short «[]»)) []]]]]]]]])])]);
        (Pcon (SOME (Short «Jump_1»)) [Pvar «v99»],App Opapp [Var (Short «arm8_enc_jump»); Var (Short «v99»)]);
        (Pcon (SOME (Short «Jumpcmp»)) [Pvar «v105»; Pvar «v104»; Pvar «v103»; Pvar «v102»],
         Mat (Var (Short «v103»))
           [(Pcon (SOME (Short «Reg_1»)) [Pvar «v100»],
             Mat (Var (Short «v105»))
               [(Pcon (SOME (Short «Equal_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_equal_reg»); Var (Short «v104»)]; Var (Short «v100»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Lower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_lower_reg»); Var (Short «v104»)]; Var (Short «v100»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Less_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_less_reg»); Var (Short «v104»)]; Var (Short «v100»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Test»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_test_reg»); Var (Short «v104»)]; Var (Short «v100»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Notequal»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_notequal_reg»); Var (Short «v104»)]; Var (Short «v100»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Notlower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_notlower_reg»); Var (Short «v104»)]; Var (Short «v100»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Notless»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_notless_reg»); Var (Short «v104»)]; Var (Short «v100»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Nottest»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_nottest_reg»); Var (Short «v104»)]; Var (Short «v100»)];
                    Var (Short «v102»)])]);
            (Pcon (SOME (Short «Imm_1»)) [Pvar «v101»],
             Mat (Var (Short «v105»))
               [(Pcon (SOME (Short «Equal_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_equal_imm»); Var (Short «v104»)]; Var (Short «v101»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Lower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_lower_imm»); Var (Short «v104»)]; Var (Short «v101»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Less_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_less_imm»); Var (Short «v104»)]; Var (Short «v101»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Test»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_test_imm»); Var (Short «v104»)]; Var (Short «v101»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Notequal»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_notequal_imm»); Var (Short «v104»)]; Var (Short «v101»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Notlower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_notlower_imm»); Var (Short «v104»)]; Var (Short «v101»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Notless»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_notless_imm»); Var (Short «v104»)]; Var (Short «v101»)];
                    Var (Short «v102»)]);
                (Pcon (SOME (Short «Nottest»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «arm8_enc_jumpcmp_nottest_imm»); Var (Short «v104»)]; Var (Short «v101»)];
                    Var (Short «v102»)])])]);
        (Pcon (SOME (Short «Call»)) [Pvar «v106»],App Opapp [Var (Short «arm8_enc_call»); Var (Short «v106»)]);
        (Pcon (SOME (Short «Jumpreg»)) [Pvar «v107»],App Opapp [Var (Short «arm8_enc_jumpreg»); Var (Short «v107»)]);
        (Pcon (SOME (Short «Loc»)) [Pvar «v109»; Pvar «v108»],
         App Opapp [App Opapp [Var (Short «arm8_enc_loc»); Var (Short «v109»)]; Var (Short «v108»)])]) -/
def arm8_enc_v : v :=
  Closure (merge_env arm8Prog_env_66 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v110"))
    (Mat (Ident («namespace».Short (implode (lit "v110"))))
      [(Pcon (some («namespace».Short (implode (lit "Inst")))) [Pvar (implode (lit "v98"))],
          Mat (Ident («namespace».Short (implode (lit "v98"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
                Ident («namespace».Short (implode (lit "arm8_enc_skip")))),
              (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "arm8_enc_const"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v49"))],
                Mat (Ident («namespace».Short (implode (lit "v49"))))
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
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_add_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_sub_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_and_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_or_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_xor_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))])]),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v4"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_add_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_sub_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_and_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_or_imm"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_xor_imm"))),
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
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_lsl_reg"))),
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
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_lsr_reg"))),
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
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_asr_reg"))),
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
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_ror_reg"))),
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
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_lsl_imm"))),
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
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_lsr_imm"))),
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
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_asr_imm"))),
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
                                            [Ident («namespace».Short (implode (lit "arm8_enc_arith_ror_imm"))),
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v10")))])])]),
                    (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                        [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_arith_div"))),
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
                                    [Ident («namespace».Short (implode (lit "arm8_enc_arith_longmul"))),
                                      Ident («namespace».Short (implode (lit "v21")))],
                                  Ident («namespace».Short (implode (lit "v20")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v18")))]),
                    (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                        [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                          Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                      Ident («namespace».Short (implode (lit "arm8_enc_skip")))),
                    (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                        [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                          Pvar (implode (lit "v27"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "arm8_enc_arith_addcarry"))),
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
                                    [Ident («namespace».Short (implode (lit "arm8_enc_arith_addoverflow"))),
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
                                    [Ident («namespace».Short (implode (lit "arm8_enc_arith_suboverflow"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v37")))],
                              Ident («namespace».Short (implode (lit "v36")))],
                          Ident («namespace».Short (implode (lit "v35")))]),
                    (Pcon (some («namespace».Short (implode (lit "Imul"))))
                        [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                          Pvar (implode (lit "v39"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v41")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              Lit (Word8 (n2w 26))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v41")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 124))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v40")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 64))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 155)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v41")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 56))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 5))],
                                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v42")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))],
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
                                                                            («namespace».Short (implode (lit "v41")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 124))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v40")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))],
                                                      Lit (Word8 (n2w 3))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 155)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 95)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 255)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith ast.And (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v42")))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 248))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 128))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 235)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [App (ast.Arith ast.Or (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v39")))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 224))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 7)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (Word8 (n2w 159)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 154)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                        [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46")),
                          Pvar (implode (lit "v45"))],
                      If
                        (Log Orelse
                          (App (ast.Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v48"))),
                              Ident («namespace».Short (implode (lit "v46")))])
                          (App (ast.Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v48"))),
                              Ident («namespace».Short (implode (lit "v45")))]))
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v46")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 56))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 5))],
                                Lit (Word8 (n2w 26))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith ast.Or (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v46")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 6))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 24))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 12))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith ast.Or (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v45")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 248))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 192))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 154)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith ast.Or (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v47")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 64))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith ast.Or (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v46")))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 248))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 2))],
                                                    Lit (Word8 (n2w 131))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v45")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 248))],
                                                        Lit (Word8 (n2w 3))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 155)),
                                                        Mat
                                                          (Con (some («namespace».Short (implode (lit "Arm8"))))
                                                            [App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v48")))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 12257113596449783808))]])
                                                          [(Pcon (some («namespace».Short (implode (lit "Arm8"))))
                                                                [Pvar (implode (lit "v43"))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v43"))),
                                                                                      Lit (Word64 (n2w 1095216660480))],
                                                                                  Lit (Word64 (n2w 32))]]],
                                                                      Lit (Word8 (n2w 0))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v43"))),
                                                                                                  Lit
                                                                                                    (Word64 (n2w 40))],
                                                                                              Lit (Word64 (n2w 32))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w 1095216660480))],
                                                                                      Lit (Word64 (n2w 32))]]],
                                                                          Lit (Word8 (n2w 0))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [App (FromTo (WordT W64) IntT)
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith ast.And
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v43"))),
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 48))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 32))],
                                                                                              Lit
                                                                                                (Word64
                                                                                                  (n2w 1095216660480))],
                                                                                          Lit (Word64 (n2w 32))]]],
                                                                              Lit (Word8 (n2w 0))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [App (FromTo (WordT W64) IntT)
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.And
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v43"))),
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                56))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 32))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        1095216660480))],
                                                                                              Lit (Word64 (n2w 32))]]],
                                                                                  Lit (Word8 (n2w 0))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]]),
                                                            (Pcon (some («namespace».Short (implode (lit "Badcode"))))
                                                                [Pvar (implode (lit "v44"))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 0)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 0)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 0)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 0)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]])]]]]]]]]])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v46")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 56))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 5))],
                                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v48")))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 248))],
                                    Lit (Word8 (n2w 3))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith ast.Or (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v46")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 6))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 24))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 12))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith ast.Or (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v45")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 248))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 192))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 154)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith ast.Or (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v48")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 56))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 5))],
                                                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v47")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))],
                                                    Lit (Word8 (n2w 3))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith ast.Or (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [Ident («namespace».Short (implode (lit "v46")))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 248))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 2))],
                                                    App (ast.Arith ast.Or (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v48")))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 6))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 24))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 128))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v45")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 248))],
                                                        Lit (Word8 (n2w 3))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 155)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]))]),
              (Pcon (some («namespace».Short (implode (lit "Mem"))))
                  [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                Mat (Ident («namespace».Short (implode (lit "v52"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                      Mat (Ident («namespace».Short (implode (lit "v54"))))
                        [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm8_enc_mem_load"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v51")))],
                                Ident («namespace».Short (implode (lit "v50")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm8_enc_mem_load8"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v51")))],
                                Ident («namespace».Short (implode (lit "v50")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm8_enc_mem_load16"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v51")))],
                                Ident («namespace».Short (implode (lit "v50")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm8_enc_mem_load32"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v51")))],
                                Ident («namespace».Short (implode (lit "v50")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm8_enc_mem_store"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v51")))],
                                Ident («namespace».Short (implode (lit "v50")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm8_enc_mem_store8"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v51")))],
                                Ident («namespace».Short (implode (lit "v50")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm8_enc_mem_store16"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v51")))],
                                Ident («namespace».Short (implode (lit "v50")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "arm8_enc_mem_store32"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v51")))],
                                Ident («namespace».Short (implode (lit "v50")))])])]),
              (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v97"))],
                Mat (Ident («namespace».Short (implode (lit "v97"))))
                  [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                        [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v56")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 5))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v56")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 32))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v55")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 96))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v57")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 224))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 87)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 159)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 154)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                        [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v59")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 5))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v59")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 32))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v58")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 96))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v60")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 224))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 135)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 159)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 154)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                        [Pvar (implode (lit "v63")), Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v62")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 56))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 5))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v62")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 32))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v61")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 96))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v63")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 224))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 23)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 159)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 154)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                        [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v64")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v65")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v64")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 192))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 96)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                        [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v66")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v67")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v66")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 64))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 97)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                        [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v68")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v69")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v68")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 192))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 97)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v69")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 56))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v69")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 32))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v69")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 248))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 96))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 30)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 103)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 0)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 84)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 26)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 0)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (Word8 (n2w 128)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 146)),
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
                                                                                                    (ast.Arith ast.And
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
                                                                                                                      "v69")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 64))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 3)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit (Word8 (n2w 103)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 158)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]]]]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                        [Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v71")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v72")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v71")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 40))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v70")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 96))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v72")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 56))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v72")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 32))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v72")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 248))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 96))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 30)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 103)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 0)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 84)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 26)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 0)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (Word8 (n2w 128)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 146)),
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
                                                                                                    (ast.Arith ast.And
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
                                                                                                                      "v72")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 64))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 3)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit (Word8 (n2w 103)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 158)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]]]]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                        [Pvar (implode (lit "v75")), Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v74")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v75")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v74")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 56))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v73")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 96))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v75")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 56))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v75")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 32))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v75")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 248))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 96))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 30)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 103)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 0)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 84)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 26)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 0)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (Word8 (n2w 128)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 146)),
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
                                                                                                    (ast.Arith ast.And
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
                                                                                                                      "v75")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 64))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 3)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit (Word8 (n2w 103)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 158)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]]]]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                        [Pvar (implode (lit "v78")), Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v77")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v78")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v77")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 8))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v76")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 96))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v78")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 56))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v78")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 32))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v78")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 248))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 96))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 30)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 103)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 0)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 84)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 26)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 0)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (Word8 (n2w 128)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 146)),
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
                                                                                                    (ast.Arith ast.And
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
                                                                                                                      "v78")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 64))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 3)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit (Word8 (n2w 103)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 158)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]]]]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                        [Pvar (implode (lit "v81")), Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v80")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v81")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v80")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 24))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v79")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 96))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v81")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 56))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v81")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 32))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v81")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 248))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 96))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 30)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 103)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 0)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 84)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 26)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 0)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (Word8 (n2w 128)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 146)),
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
                                                                                                    (ast.Arith ast.And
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
                                                                                                                      "v81")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 64))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 3)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit (Word8 (n2w 103)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 158)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]]]]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                        [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v83")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v84")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v84")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 2))],
                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v83")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v82")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 64))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 31)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v84")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 56))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 5))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v84")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 32))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v84")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 248))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 96))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 30)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 103)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 0)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 84)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 26)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 0)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (Word8 (n2w 128)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 146)),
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
                                                                                                    (ast.Arith ast.And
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
                                                                                                                      "v84")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 64))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 3)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit (Word8 (n2w 103)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 158)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]]]]]]]]]]]]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                        [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v85")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v86")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v85")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 6))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 24))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 64))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 96)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                        [Pvar (implode (lit "v89")), Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v87")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v89")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v87")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 6))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 24))],
                                  Lit (Word8 (n2w 3))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 102)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 158)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                        [Pvar (implode (lit "v92")), Pvar (implode (lit "v91")), Pvar (implode (lit "v90"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v91")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v92")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 248))],
                                  Lit (Word8 (n2w 3))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v91")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 6))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 24))],
                                  Lit (Word8 (n2w 3))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 103)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 158)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                        [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v93")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              Lit (Word8 (n2w 26))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v93")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 6))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 24))],
                                  Lit (Word8 (n2w 3))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 96)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v94")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 64))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 3)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 39)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 30)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                        [Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v95")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 56))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 5))],
                              Lit (Word8 (n2w 26))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v95")))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 6))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 24))],
                                  Lit (Word8 (n2w 3))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 38)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 30)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v96")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 64))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 3)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 98)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 30)),
                                                      Con (some («namespace».Short (implode (lit "[]"))))
                                                        []]]]]]]]])])]),
        (Pcon (some («namespace».Short (implode (lit "Jump_1")))) [Pvar (implode (lit "v99"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "arm8_enc_jump"))),
              Ident («namespace».Short (implode (lit "v99")))]),
        (Pcon (some («namespace».Short (implode (lit "Jumpcmp"))))
            [Pvar (implode (lit "v105")), Pvar (implode (lit "v104")), Pvar (implode (lit "v103")),
              Pvar (implode (lit "v102"))],
          Mat (Ident («namespace».Short (implode (lit "v103"))))
            [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v100"))],
                Mat (Ident («namespace».Short (implode (lit "v105"))))
                  [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_equal_reg"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v100")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_lower_reg"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v100")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_less_reg"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v100")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Test")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_test_reg"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v100")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_notequal_reg"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v100")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_notlower_reg"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v100")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_notless_reg"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v100")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_nottest_reg"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v100")))],
                          Ident («namespace».Short (implode (lit "v102")))])]),
              (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v101"))],
                Mat (Ident («namespace».Short (implode (lit "v105"))))
                  [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_equal_imm"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v101")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_lower_imm"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v101")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_less_imm"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v101")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Test")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_test_imm"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v101")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_notequal_imm"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v101")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_notlower_imm"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v101")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_notless_imm"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v101")))],
                          Ident («namespace».Short (implode (lit "v102")))]),
                    (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "arm8_enc_jumpcmp_nottest_imm"))),
                                  Ident («namespace».Short (implode (lit "v104")))],
                              Ident («namespace».Short (implode (lit "v101")))],
                          Ident («namespace».Short (implode (lit "v102")))])])]),
        (Pcon (some («namespace».Short (implode (lit "Call")))) [Pvar (implode (lit "v106"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "arm8_enc_call"))),
              Ident («namespace».Short (implode (lit "v106")))]),
        (Pcon (some («namespace».Short (implode (lit "Jumpreg")))) [Pvar (implode (lit "v107"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "arm8_enc_jumpreg"))),
              Ident («namespace».Short (implode (lit "v107")))]),
        (Pcon (some («namespace».Short (implode (lit "Loc"))))
            [Pvar (implode (lit "v109")), Pvar (implode (lit "v108"))],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "arm8_enc_loc"))),
                  Ident («namespace».Short (implode (lit "v109")))],
              Ident («namespace».Short (implode (lit "v108")))])])

/- HOL4: arm8Prog_env_67 = write «arm8_enc» arm8_enc_v arm8Prog_env_66 -/
def arm8Prog_env_67 : sem_env v := write (implode (lit "arm8_enc")) arm8_enc_v arm8Prog_env_66

/- HOL4: valid_immediate_1_v =
  Closure (merge_env arm8Prog_env_67 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (If
          (Log Orelse (App Equality [Var (Short «v1»); Con (SOME (Short «Inl»)) [Con (SOME (Short «Add»)) []]])
             (Log Orelse (App Equality [Var (Short «v1»); Con (SOME (Short «Inl»)) [Con (SOME (Short «Sub»)) []]])
                (Log Orelse (App Equality [Var (Short «v1»); Con (SOME (Short «Inr»)) [Con (SOME (Short «Less_1»)) []]])
                   (Log Orelse
                      (App Equality [Var (Short «v1»); Con (SOME (Short «Inr»)) [Con (SOME (Short «Lower»)) []]])
                      (Log Orelse
                         (App Equality [Var (Short «v1»); Con (SOME (Short «Inr»)) [Con (SOME (Short «Equal_1»)) []]])
                         (Log Orelse
                            (App Equality [Var (Short «v1»); Con (SOME (Short «Inr»)) [Con (SOME (Short «Notless»)) []]])
                            (Log Orelse
                               (App Equality
                                  [Var (Short «v1»); Con (SOME (Short «Inr»)) [Con (SOME (Short «Notlower»)) []]])
                               (App Equality
                                  [Var (Short «v1»); Con (SOME (Short «Inr»)) [Con (SOME (Short «Notequal»)) []]]))))))))
          (Log Orelse
             (App (Test Equal (WordT W64))
                [App (Arith And (WordT W64)) [Lit (Word64 0xFFFFFFFFFFFFF000w); Var (Short «v2»)]; Lit (Word64 0w)])
             (App (Test Equal (WordT W64))
                [App (Arith And (WordT W64)) [Lit (Word64 0xFFFFFFFFFF000FFFw); Var (Short «v2»)]; Lit (Word64 0w)]))
          (App Opapp [Var (Long «Option» (Short «isSome»)); App Opapp [Var (Short «encodebitmask»); Var (Short «v2»)]]))) -/
def valid_immediate_1_v : v :=
  Closure (merge_env arm8Prog_env_67 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If
        (Log Orelse
          (App Equality
            [Ident («namespace».Short (implode (lit "v1"))),
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con (some («namespace».Short (implode (lit "Add")))) []]])
          (Log Orelse
            (App Equality
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "Sub")))) []]])
            (Log Orelse
              (App Equality
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "Inr"))))
                    [Con (some («namespace».Short (implode (lit "Less_1")))) []]])
              (Log Orelse
                (App Equality
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con (some («namespace».Short (implode (lit "Inr"))))
                      [Con (some («namespace».Short (implode (lit "Lower")))) []]])
                (Log Orelse
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con (some («namespace».Short (implode (lit "Inr"))))
                        [Con (some («namespace».Short (implode (lit "Equal_1")))) []]])
                  (Log Orelse
                    (App Equality
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con (some («namespace».Short (implode (lit "Inr"))))
                          [Con (some («namespace».Short (implode (lit "Notless")))) []]])
                    (Log Orelse
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Con (some («namespace».Short (implode (lit "Inr"))))
                            [Con (some («namespace».Short (implode (lit "Notlower")))) []]])
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Con (some («namespace».Short (implode (lit "Inr"))))
                            [Con (some («namespace».Short (implode (lit "Notequal")))) []]]))))))))
        (Log Orelse
          (App (ast.Test ast.Equal (WordT W64))
            [App (ast.Arith ast.And (WordT W64))
                [Lit (Word64 (n2w 18446744073709547520)), Ident («namespace».Short (implode (lit "v2")))],
              Lit (Word64 (n2w 0))])
          (App (ast.Test ast.Equal (WordT W64))
            [App (ast.Arith ast.And (WordT W64))
                [Lit (Word64 (n2w 18446744073692778495)), Ident («namespace».Short (implode (lit "v2")))],
              Lit (Word64 (n2w 0))]))
        (App Opapp
          [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "isSome")))),
            App Opapp
              [Ident («namespace».Short (implode (lit "encodebitmask"))),
                Ident («namespace».Short (implode (lit "v2")))]])))

/- HOL4: arm8Prog_env_68 = write «valid_immediate_1» valid_immediate_1_v arm8Prog_env_67 -/
def arm8Prog_env_68 : sem_env v :=
  write (implode (lit "valid_immediate_1")) valid_immediate_1_v arm8Prog_env_67

/- HOL4: arm8_valid_imm_v =
  Closure (merge_env arm8Prog_env_68 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [Var (Short «valid_immediate_1»); Var (Short «v1»)];
           App (FromTo IntT (WordT W64)) [Var (Short «v2»)]])) -/
def arm8_valid_imm_v : v :=
  Closure (merge_env arm8Prog_env_68 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "valid_immediate_1"))),
              Ident («namespace».Short (implode (lit "v1")))],
          App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]]))

/- HOL4: arm8Prog_env_69 = write «arm8_valid_imm» arm8_valid_imm_v arm8Prog_env_68 -/
def arm8Prog_env_69 : sem_env v := write (implode (lit "arm8_valid_imm")) arm8_valid_imm_v arm8Prog_env_68

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def arm8_config_v : v := (HOL.Aux.specPick fun x => ASM_ASM_CONFIG_TYPE arm8_config x ∧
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
          (merge_env arm8Prog_env_69 (merge_env arm7Prog_env_79 init_env))
          (Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Con (some («namespace».Short (implode (lit "Armv8")))) [],
              Ident («namespace».Short (implode (lit "arm8_enc"))),
              App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
              Lit (IntLit (int_of_num 2)),
              Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 30))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (IntLit (int_of_num 18)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (IntLit (int_of_num 26)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (IntLit (int_of_num 31)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Lit (IntLit (int_of_num 32)), Lit (IntLit (int_of_num 32)),
              App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
              Ident («namespace».Short (implode (lit "arm8_valid_imm"))),
              Con none [Lit (IntLit (-int_of_num 4351)), Lit (IntLit (int_of_num 4350))],
              Con none [Lit (IntLit (-int_of_num 4351)), Lit (IntLit (int_of_num 4350))],
              Con none [Lit (IntLit (-int_of_num 256)), Lit (IntLit (int_of_num 4095))],
              Con none [Lit (IntLit (-int_of_num 134217728)), Lit (IntLit (int_of_num 134217727))],
              Con none [Lit (IntLit (-int_of_num 1048572)), Lit (IntLit (int_of_num 1048579))],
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
              [Con (some («namespace».Short (implode (lit "Armv8")))) [],
                Ident («namespace».Short (implode (lit "arm8_enc"))),
                App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Lit (IntLit (int_of_num 2)),
                Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 30))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (IntLit (int_of_num 18)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (IntLit (int_of_num 26)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (IntLit (int_of_num 31)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Lit (IntLit (int_of_num 32)), Lit (IntLit (int_of_num 32)),
                App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Ident («namespace».Short (implode (lit "arm8_valid_imm"))),
                Con none [Lit (IntLit (-int_of_num 4351)), Lit (IntLit (int_of_num 4350))],
                Con none [Lit (IntLit (-int_of_num 4351)), Lit (IntLit (int_of_num 4350))],
                Con none [Lit (IntLit (-int_of_num 256)), Lit (IntLit (int_of_num 4095))],
                Con none [Lit (IntLit (-int_of_num 134217728)), Lit (IntLit (int_of_num 134217727))],
                Con none [Lit (IntLit (-int_of_num 1048572)), Lit (IntLit (int_of_num 1048579))],
                Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147483647))]]) →
          refs' = [])).val

/- HOL4: arm8Prog_env_70 = write «arm8_config» arm8_config_v arm8Prog_env_69 -/
def arm8Prog_env_70 : sem_env v := write (implode (lit "arm8_config")) arm8_config_v arm8Prog_env_69

/- HOL4: ∀v4 v3. rotate_side v4 v3 ⇔ v4 ≠ [] -/
def rotate_side (v4 : List Prop) (v3 : Nat) : Prop := ¬v4 = []

/- HOL4: arm8Prog_env_71 = write_mod «arm8Prog» arm8Prog_env_70 arm7Prog_env_79 -/
def arm8Prog_env_71 : sem_env v := write_mod (implode (lit "arm8Prog")) arm8Prog_env_70 arm7Prog_env_79

/- HOL4: (∀v. ARM8_SHIFTTYPE_TYPE ShiftType_LSL v ⇔ v = Conv (SOME (TypeStamp «Shifttype_lsl» 72 0)) []) ∧
  (∀v. ARM8_SHIFTTYPE_TYPE ShiftType_LSR v ⇔ v = Conv (SOME (TypeStamp «Shifttype_lsr» 72 1)) []) ∧
  (∀v. ARM8_SHIFTTYPE_TYPE ShiftType_ASR v ⇔ v = Conv (SOME (TypeStamp «Shifttype_asr» 72 2)) []) ∧
  ∀v. ARM8_SHIFTTYPE_TYPE ShiftType_ROR v ⇔ v = Conv (SOME (TypeStamp «Shifttype_ror» 72 3)) [] -/
def ARM8_SHIFTTYPE_TYPE : ShiftType → semanticPrimitives.v → Prop
  | ShiftType.ShiftType_LSL, v => v = Conv (some (TypeStamp (implode (lit "Shifttype_lsl")) 72 0)) []
  | ShiftType.ShiftType_LSR, v => v = Conv (some (TypeStamp (implode (lit "Shifttype_lsr")) 72 1)) []
  | ShiftType.ShiftType_ASR, v => v = Conv (some (TypeStamp (implode (lit "Shifttype_asr")) 72 2)) []
  | ShiftType.ShiftType_ROR, v => v = Conv (some (TypeStamp (implode (lit "Shifttype_ror")) 72 3)) []

/- HOL4: ∀a b c. arm8_enc_Mem_Store a b c = arm8_enc (Inst (Mem Store a (Addr b c))) -/
def arm8_enc_Mem_Store (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (Mem Store a (Addr b c)))

/- HOL4: ∀a b c. arm8_enc_Mem_Store8 a b c = arm8_enc (Inst (Mem Store8 a (Addr b c))) -/
def arm8_enc_Mem_Store8 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (Mem Store8 a (Addr b c)))

/- HOL4: ∀a b c. arm8_enc_Mem_Store32 a b c = arm8_enc (Inst (Mem Store32 a (Addr b c))) -/
def arm8_enc_Mem_Store32 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (Mem Store32 a (Addr b c)))

/- HOL4: ∀a b c. arm8_enc_Mem_Store16 a b c = arm8_enc (Inst (Mem Store16 a (Addr b c))) -/
def arm8_enc_Mem_Store16 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (Mem Store16 a (Addr b c)))

/- HOL4: ∀a b c. arm8_enc_Mem_Load a b c = arm8_enc (Inst (Mem Load a (Addr b c))) -/
def arm8_enc_Mem_Load (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (Mem Load a (Addr b c)))

/- HOL4: ∀a b c. arm8_enc_Mem_Load8 a b c = arm8_enc (Inst (Mem Load8 a (Addr b c))) -/
def arm8_enc_Mem_Load8 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (Mem Load8 a (Addr b c)))

/- HOL4: ∀a b c. arm8_enc_Mem_Load32 a b c = arm8_enc (Inst (Mem Load32 a (Addr b c))) -/
def arm8_enc_Mem_Load32 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (Mem Load32 a (Addr b c)))

/- HOL4: ∀a b c. arm8_enc_Mem_Load16 a b c = arm8_enc (Inst (Mem Load16 a (Addr b c))) -/
def arm8_enc_Mem_Load16 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (Mem Load16 a (Addr b c)))

/- HOL4: ∀n c. arm8_enc_Loc n c = arm8_enc (Loc n c) -/
def arm8_enc_Loc (n : Nat) (c : Int) : List (word (Fin 8)) := arm8_enc (Loc n c)

/- HOL4: ∀c. arm8_enc_JumpReg c = arm8_enc (JumpReg c) -/
def arm8_enc_JumpReg (c : Nat) : List (word (Fin 8)) := arm8_enc (JumpReg c)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_Test_Reg n c c0 = arm8_enc (JumpCmp Test n (Reg c) c0) -/
def arm8_enc_JumpCmp_Test_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp asm.Test n (Reg c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_Test_Imm n c c0 = arm8_enc (JumpCmp Test n (Imm c) c0) -/
def arm8_enc_JumpCmp_Test_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp asm.Test n (Imm c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_NotTest_Reg n c c0 = arm8_enc (JumpCmp NotTest n (Reg c) c0) -/
def arm8_enc_JumpCmp_NotTest_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp NotTest n (Reg c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_NotTest_Imm n c c0 = arm8_enc (JumpCmp NotTest n (Imm c) c0) -/
def arm8_enc_JumpCmp_NotTest_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp NotTest n (Imm c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_NotLower_Reg n c c0 = arm8_enc (JumpCmp NotLower n (Reg c) c0) -/
def arm8_enc_JumpCmp_NotLower_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp NotLower n (Reg c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_NotLower_Imm n c c0 = arm8_enc (JumpCmp NotLower n (Imm c) c0) -/
def arm8_enc_JumpCmp_NotLower_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp NotLower n (Imm c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_NotLess_Reg n c c0 = arm8_enc (JumpCmp NotLess n (Reg c) c0) -/
def arm8_enc_JumpCmp_NotLess_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp NotLess n (Reg c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_NotLess_Imm n c c0 = arm8_enc (JumpCmp NotLess n (Imm c) c0) -/
def arm8_enc_JumpCmp_NotLess_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp NotLess n (Imm c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_NotEqual_Reg n c c0 = arm8_enc (JumpCmp NotEqual n (Reg c) c0) -/
def arm8_enc_JumpCmp_NotEqual_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp NotEqual n (Reg c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_NotEqual_Imm n c c0 = arm8_enc (JumpCmp NotEqual n (Imm c) c0) -/
def arm8_enc_JumpCmp_NotEqual_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp NotEqual n (Imm c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_Lower_Reg n c c0 = arm8_enc (JumpCmp Lower n (Reg c) c0) -/
def arm8_enc_JumpCmp_Lower_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp Lower n (Reg c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_Lower_Imm n c c0 = arm8_enc (JumpCmp Lower n (Imm c) c0) -/
def arm8_enc_JumpCmp_Lower_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp Lower n (Imm c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_Less_Reg n c c0 = arm8_enc (JumpCmp Less n (Reg c) c0) -/
def arm8_enc_JumpCmp_Less_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp asm.Less n (Reg c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_Less_Imm n c c0 = arm8_enc (JumpCmp Less n (Imm c) c0) -/
def arm8_enc_JumpCmp_Less_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp asm.Less n (Imm c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_Equal_Reg n c c0 = arm8_enc (JumpCmp Equal n (Reg c) c0) -/
def arm8_enc_JumpCmp_Equal_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp asm.Equal n (Reg c) c0)

/- HOL4: ∀n c c0. arm8_enc_JumpCmp_Equal_Imm n c c0 = arm8_enc (JumpCmp Equal n (Imm c) c0) -/
def arm8_enc_JumpCmp_Equal_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  arm8_enc (JumpCmp asm.Equal n (Imm c) c0)

/- HOL4: ∀c. arm8_enc_Jump c = arm8_enc (Jump c) -/
def arm8_enc_Jump (c : Int) : List (word (Fin 8)) := arm8_enc (Jump c)

/- HOL4: ∀n c. arm8_enc_Const n c = arm8_enc (Inst (Const n c)) -/
def arm8_enc_Const (n : Nat) (c : Int) : List (word (Fin 8)) := arm8_enc (Inst (Const n c))

/- HOL4: ∀c. arm8_enc_Call c = arm8_enc (Call c) -/
def arm8_enc_Call (c : Int) : List (word (Fin 8)) := arm8_enc (Call c)

/- HOL4: ∀a b c. arm8_enc_Arith_Xor_Reg a b c = arm8_enc (Inst (Arith (Binop Xor a b (Reg c)))) -/
def arm8_enc_Arith_Xor_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (Binop asm.Xor a b (Reg c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Xor_Imm a b c = arm8_enc (Inst (Arith (Binop Xor a b (Imm c)))) -/
def arm8_enc_Arith_Xor_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (Binop asm.Xor a b (Imm c))))

/- HOL4: ∀a b c d. arm8_enc_Arith_SubOverflow a b c d = arm8_enc (Inst (Arith (SubOverflow a b c d))) -/
def arm8_enc_Arith_SubOverflow (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (SubOverflow a b c d)))

/- HOL4: ∀a b c. arm8_enc_Arith_Sub_Reg a b c = arm8_enc (Inst (Arith (Binop Sub a b (Reg c)))) -/
def arm8_enc_Arith_Sub_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (Binop asm.Sub a b (Reg c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Sub_Imm a b c = arm8_enc (Inst (Arith (Binop Sub a b (Imm c)))) -/
def arm8_enc_Arith_Sub_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (Binop asm.Sub a b (Imm c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Ror_Reg a b c = arm8_enc (Inst (Arith (Shift Ror a b (Reg c)))) -/
def arm8_enc_Arith_Ror_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (asm.Shift Ror a b (Reg c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Ror_Imm a b c = arm8_enc (Inst (Arith (Shift Ror a b (Imm c)))) -/
def arm8_enc_Arith_Ror_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (asm.Shift Ror a b (Imm c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Or_Reg a b c = arm8_enc (Inst (Arith (Binop Or a b (Reg c)))) -/
def arm8_enc_Arith_Or_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (Binop asm.Or a b (Reg c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Or_Imm a b c = arm8_enc (Inst (Arith (Binop Or a b (Imm c)))) -/
def arm8_enc_Arith_Or_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (Binop asm.Or a b (Imm c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Lsr_Reg a b c = arm8_enc (Inst (Arith (Shift Lsr a b (Reg c)))) -/
def arm8_enc_Arith_Lsr_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (asm.Shift Lsr a b (Reg c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Lsr_Imm a b c = arm8_enc (Inst (Arith (Shift Lsr a b (Imm c)))) -/
def arm8_enc_Arith_Lsr_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (asm.Shift Lsr a b (Imm c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Lsl_Reg a b c = arm8_enc (Inst (Arith (Shift Lsl a b (Reg c)))) -/
def arm8_enc_Arith_Lsl_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (asm.Shift Lsl a b (Reg c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Lsl_Imm a b c = arm8_enc (Inst (Arith (Shift Lsl a b (Imm c)))) -/
def arm8_enc_Arith_Lsl_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (asm.Shift Lsl a b (Imm c))))

/- HOL4: ∀a b c d. arm8_enc_Arith_LongMul a b c d = arm8_enc (Inst (Arith (LongMul a b c d))) -/
def arm8_enc_Arith_LongMul (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (LongMul a b c d)))

/- HOL4: ∀a b c d e. arm8_enc_Arith_LongDiv a b c d e = arm8_enc (Inst (Arith (LongDiv a b c d e))) -/
def arm8_enc_Arith_LongDiv (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (LongDiv a b c d e)))

/- HOL4: ∀a b c. arm8_enc_Arith_Div a b c = arm8_enc (Inst (Arith (Div a b c))) -/
def arm8_enc_Arith_Div (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (asm.Div a b c)))

/- HOL4: ∀a b c. arm8_enc_Arith_Asr_Reg a b c = arm8_enc (Inst (Arith (Shift Asr a b (Reg c)))) -/
def arm8_enc_Arith_Asr_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (asm.Shift Asr a b (Reg c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Asr_Imm a b c = arm8_enc (Inst (Arith (Shift Asr a b (Imm c)))) -/
def arm8_enc_Arith_Asr_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (asm.Shift Asr a b (Imm c))))

/- HOL4: ∀a b c. arm8_enc_Arith_And_Reg a b c = arm8_enc (Inst (Arith (Binop And a b (Reg c)))) -/
def arm8_enc_Arith_And_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (Binop asm.And a b (Reg c))))

/- HOL4: ∀a b c. arm8_enc_Arith_And_Imm a b c = arm8_enc (Inst (Arith (Binop And a b (Imm c)))) -/
def arm8_enc_Arith_And_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (Binop asm.And a b (Imm c))))

/- HOL4: ∀a b c d. arm8_enc_Arith_AddOverflow a b c d = arm8_enc (Inst (Arith (AddOverflow a b c d))) -/
def arm8_enc_Arith_AddOverflow (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (AddOverflow a b c d)))

/- HOL4: ∀a b c d. arm8_enc_Arith_AddCarry a b c d = arm8_enc (Inst (Arith (AddCarry a b c d))) -/
def arm8_enc_Arith_AddCarry (a : Nat) (b : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (AddCarry a b c d)))

/- HOL4: ∀a b c. arm8_enc_Arith_Add_Reg a b c = arm8_enc (Inst (Arith (Binop Add a b (Reg c)))) -/
def arm8_enc_Arith_Add_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (Binop asm.Add a b (Reg c))))

/- HOL4: ∀a b c. arm8_enc_Arith_Add_Imm a b c = arm8_enc (Inst (Arith (Binop Add a b (Imm c)))) -/
def arm8_enc_Arith_Add_Imm (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  arm8_enc (Inst (asm.Arith (Binop asm.Add a b (Imm c))))

end arm8Prog
