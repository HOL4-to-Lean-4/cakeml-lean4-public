import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog1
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

/- HOL4: arm8_enc_jumpcmp_notequal_reg_v =
  Closure (merge_env arm8Prog_env_24 (merge_env arm7Prog_env_79 init_env)) «v5»
    (Fun «v3»
       (Fun «v4»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)]; Lit (Word8 31w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 235w);
                       Mat
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith Add (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                               Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)];
                                         Lit (Word64 0x7FFFFw)]; Lit (Word64 2w)];
                                   If
                                     (App (Test Equal (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                                     Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)];
                                               Lit (Word64 1w)]; Lit (Word64 43w)]; Lit (Word64 0x80000000000w)])
                                     (Lit (Word64 0xFFFFFFFFFFE00000w)) (Lit (Word64 0w))]])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)];
                                            Lit (Word64 0x7FFFFw)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                   Lit (Word64 0x5400000100000000w)]])
                            (Con (SOME (Short «Badcode»))
                               [Con (SOME (Short «::»))
                                  [Lit (Char #"B");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"r");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"a");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"n");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"c");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"h");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"C");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"o");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"n");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"d");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"i");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"t");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"i");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"o");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"n");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"a");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"l");
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]]))) -/
def arm8_enc_jumpcmp_notequal_reg_v : v :=
  Closure (merge_env arm8Prog_env_24 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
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
                      [Lit (Word8 (n2w 235)),
                        Mat
                          (If
                            (App (ast.Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                    Lit (Word64 (n2w 18446744073709551612))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.Add (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v4")))],
                                                    Lit (Word64 (n2w 18446744073709551612))],
                                                Lit (Word64 (n2w 2))],
                                            Lit (Word64 (n2w 524287))],
                                        Lit (Word64 (n2w 2))],
                                    If
                                      (App (ast.Test ast.Equal (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v4")))],
                                                          Lit (Word64 (n2w 18446744073709551612))],
                                                      Lit (Word64 (n2w 20))],
                                                  Lit (Word64 (n2w 1))],
                                              Lit (Word64 (n2w 43))],
                                          Lit (Word64 (n2w 8796093022208))])
                                      (Lit (Word64 (n2w 18446744073707454464))) (Lit (Word64 (n2w 0)))]])
                            (Con (some («namespace».Short (implode (lit "Arm8"))))
                              [App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.Add (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v4")))],
                                                        Lit (Word64 (n2w 18446744073709551612))],
                                                    Lit (Word64 (n2w 2))],
                                                Lit (Word64 (n2w 524287))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 5))],
                                    Lit (Word64 (n2w 6052837903480913920))]])
                            (Con (some («namespace».Short (implode (lit "Badcode"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 66)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 114)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 97)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 110)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 99)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 104)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 67)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 111)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 110)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 100)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 105)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 116)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 105)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 111)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 110)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit (ast.Char (CHR 97)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 108)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]]]]]]]]]]]]]]]]]))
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
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]]])))

/- HOL4: arm8Prog_env_25 = write «arm8_enc_jumpcmp_notequal_reg» arm8_enc_jumpcmp_notequal_reg_v arm8Prog_env_24 -/
def arm8Prog_env_25 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_notequal_reg")) arm8_enc_jumpcmp_notequal_reg_v arm8Prog_env_24

/- HOL4: arm8_enc_jumpcmp_test_reg_v =
  Closure (merge_env arm8Prog_env_25 (merge_env arm7Prog_env_79 init_env)) «v5»
    (Fun «v3»
       (Fun «v4»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)]; Lit (Word8 31w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 234w);
                       Mat
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith Add (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                               Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)];
                                         Lit (Word64 0x7FFFFw)]; Lit (Word64 2w)];
                                   If
                                     (App (Test Equal (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                                     Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)];
                                               Lit (Word64 1w)]; Lit (Word64 43w)]; Lit (Word64 0x80000000000w)])
                                     (Lit (Word64 0xFFFFFFFFFFE00000w)) (Lit (Word64 0w))]])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)];
                                            Lit (Word64 0x7FFFFw)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                   Lit (Word64 0x5400000000000000w)]])
                            (Con (SOME (Short «Badcode»))
                               [Con (SOME (Short «::»))
                                  [Lit (Char #"B");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"r");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"a");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"n");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"c");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"h");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"C");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"o");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"n");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"d");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"i");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"t");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"i");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"o");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"n");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"a");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"l");
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]]))) -/
def arm8_enc_jumpcmp_test_reg_v : v :=
  Closure (merge_env arm8Prog_env_25 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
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
                      [Lit (Word8 (n2w 234)),
                        Mat
                          (If
                            (App (ast.Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                    Lit (Word64 (n2w 18446744073709551612))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.Add (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v4")))],
                                                    Lit (Word64 (n2w 18446744073709551612))],
                                                Lit (Word64 (n2w 2))],
                                            Lit (Word64 (n2w 524287))],
                                        Lit (Word64 (n2w 2))],
                                    If
                                      (App (ast.Test ast.Equal (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v4")))],
                                                          Lit (Word64 (n2w 18446744073709551612))],
                                                      Lit (Word64 (n2w 20))],
                                                  Lit (Word64 (n2w 1))],
                                              Lit (Word64 (n2w 43))],
                                          Lit (Word64 (n2w 8796093022208))])
                                      (Lit (Word64 (n2w 18446744073707454464))) (Lit (Word64 (n2w 0)))]])
                            (Con (some («namespace».Short (implode (lit "Arm8"))))
                              [App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.Add (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v4")))],
                                                        Lit (Word64 (n2w 18446744073709551612))],
                                                    Lit (Word64 (n2w 2))],
                                                Lit (Word64 (n2w 524287))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 5))],
                                    Lit (Word64 (n2w 6052837899185946624))]])
                            (Con (some («namespace».Short (implode (lit "Badcode"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 66)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 114)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 97)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 110)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 99)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 104)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 67)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 111)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 110)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 100)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 105)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 116)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 105)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 111)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 110)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit (ast.Char (CHR 97)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 108)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]]]]]]]]]]]]]]]]]))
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
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]]])))

/- HOL4: arm8Prog_env_26 = write «arm8_enc_jumpcmp_test_reg» arm8_enc_jumpcmp_test_reg_v arm8Prog_env_25 -/
def arm8Prog_env_26 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_test_reg")) arm8_enc_jumpcmp_test_reg_v arm8Prog_env_25

/- HOL4: arm8_enc_jumpcmp_less_reg_v =
  Closure (merge_env arm8Prog_env_26 (merge_env arm7Prog_env_79 init_env)) «v5»
    (Fun «v3»
       (Fun «v4»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)]; Lit (Word8 31w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 235w);
                       Mat
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith Add (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                               Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)];
                                         Lit (Word64 0x7FFFFw)]; Lit (Word64 2w)];
                                   If
                                     (App (Test Equal (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                                     Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)];
                                               Lit (Word64 1w)]; Lit (Word64 43w)]; Lit (Word64 0x80000000000w)])
                                     (Lit (Word64 0xFFFFFFFFFFE00000w)) (Lit (Word64 0w))]])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)];
                                            Lit (Word64 0x7FFFFw)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                   Lit (Word64 0x5400000B00000000w)]])
                            (Con (SOME (Short «Badcode»))
                               [Con (SOME (Short «::»))
                                  [Lit (Char #"B");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"r");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"a");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"n");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"c");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"h");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"C");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"o");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"n");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"d");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"i");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"t");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"i");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"o");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"n");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"a");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"l");
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]]))) -/
def arm8_enc_jumpcmp_less_reg_v : v :=
  Closure (merge_env arm8Prog_env_26 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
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
                      [Lit (Word8 (n2w 235)),
                        Mat
                          (If
                            (App (ast.Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                    Lit (Word64 (n2w 18446744073709551612))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.Add (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v4")))],
                                                    Lit (Word64 (n2w 18446744073709551612))],
                                                Lit (Word64 (n2w 2))],
                                            Lit (Word64 (n2w 524287))],
                                        Lit (Word64 (n2w 2))],
                                    If
                                      (App (ast.Test ast.Equal (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v4")))],
                                                          Lit (Word64 (n2w 18446744073709551612))],
                                                      Lit (Word64 (n2w 20))],
                                                  Lit (Word64 (n2w 1))],
                                              Lit (Word64 (n2w 43))],
                                          Lit (Word64 (n2w 8796093022208))])
                                      (Lit (Word64 (n2w 18446744073707454464))) (Lit (Word64 (n2w 0)))]])
                            (Con (some («namespace».Short (implode (lit "Arm8"))))
                              [App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.Add (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v4")))],
                                                        Lit (Word64 (n2w 18446744073709551612))],
                                                    Lit (Word64 (n2w 2))],
                                                Lit (Word64 (n2w 524287))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 5))],
                                    Lit (Word64 (n2w 6052837946430586880))]])
                            (Con (some («namespace».Short (implode (lit "Badcode"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 66)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 114)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 97)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 110)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 99)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 104)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 67)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 111)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 110)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 100)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 105)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 116)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 105)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 111)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 110)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit (ast.Char (CHR 97)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 108)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]]]]]]]]]]]]]]]]]))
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
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]]])))

/- HOL4: arm8Prog_env_27 = write «arm8_enc_jumpcmp_less_reg» arm8_enc_jumpcmp_less_reg_v arm8Prog_env_26 -/
def arm8Prog_env_27 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_less_reg")) arm8_enc_jumpcmp_less_reg_v arm8Prog_env_26

/- HOL4: arm8_enc_jumpcmp_lower_reg_v =
  Closure (merge_env arm8Prog_env_27 (merge_env arm7Prog_env_79 init_env)) «v5»
    (Fun «v3»
       (Fun «v4»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)]; Lit (Word8 31w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 235w);
                       Mat
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith Add (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                               Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)];
                                         Lit (Word64 0x7FFFFw)]; Lit (Word64 2w)];
                                   If
                                     (App (Test Equal (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                                     Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)];
                                               Lit (Word64 1w)]; Lit (Word64 43w)]; Lit (Word64 0x80000000000w)])
                                     (Lit (Word64 0xFFFFFFFFFFE00000w)) (Lit (Word64 0w))]])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)];
                                            Lit (Word64 0x7FFFFw)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                   Lit (Word64 0x5400000300000000w)]])
                            (Con (SOME (Short «Badcode»))
                               [Con (SOME (Short «::»))
                                  [Lit (Char #"B");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"r");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"a");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"n");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"c");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"h");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"C");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"o");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"n");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"d");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"i");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"t");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"i");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"o");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"n");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"a");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"l");
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]]))) -/
def arm8_enc_jumpcmp_lower_reg_v : v :=
  Closure (merge_env arm8Prog_env_27 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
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
                      [Lit (Word8 (n2w 235)),
                        Mat
                          (If
                            (App (ast.Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                    Lit (Word64 (n2w 18446744073709551612))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.Add (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v4")))],
                                                    Lit (Word64 (n2w 18446744073709551612))],
                                                Lit (Word64 (n2w 2))],
                                            Lit (Word64 (n2w 524287))],
                                        Lit (Word64 (n2w 2))],
                                    If
                                      (App (ast.Test ast.Equal (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v4")))],
                                                          Lit (Word64 (n2w 18446744073709551612))],
                                                      Lit (Word64 (n2w 20))],
                                                  Lit (Word64 (n2w 1))],
                                              Lit (Word64 (n2w 43))],
                                          Lit (Word64 (n2w 8796093022208))])
                                      (Lit (Word64 (n2w 18446744073707454464))) (Lit (Word64 (n2w 0)))]])
                            (Con (some («namespace».Short (implode (lit "Arm8"))))
                              [App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.Add (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v4")))],
                                                        Lit (Word64 (n2w 18446744073709551612))],
                                                    Lit (Word64 (n2w 2))],
                                                Lit (Word64 (n2w 524287))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 5))],
                                    Lit (Word64 (n2w 6052837912070848512))]])
                            (Con (some («namespace».Short (implode (lit "Badcode"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 66)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 114)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 97)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 110)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 99)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 104)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 67)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 111)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 110)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 100)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 105)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 116)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 105)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 111)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 110)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit (ast.Char (CHR 97)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 108)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]]]]]]]]]]]]]]]]]))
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
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]]])))

/- HOL4: arm8Prog_env_28 = write «arm8_enc_jumpcmp_lower_reg» arm8_enc_jumpcmp_lower_reg_v arm8Prog_env_27 -/
def arm8Prog_env_28 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_lower_reg")) arm8_enc_jumpcmp_lower_reg_v arm8Prog_env_27

/- HOL4: arm8_enc_jumpcmp_equal_reg_v =
  Closure (merge_env arm8Prog_env_28 (merge_env arm7Prog_env_79 init_env)) «v5»
    (Fun «v3»
       (Fun «v4»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)]; Lit (Word8 56w)];
                       Lit (Word8 3w)]; Lit (Word8 5w)]; Lit (Word8 31w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 235w);
                       Mat
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith Add (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                               Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)];
                                         Lit (Word64 0x7FFFFw)]; Lit (Word64 2w)];
                                   If
                                     (App (Test Equal (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                                     Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)];
                                               Lit (Word64 1w)]; Lit (Word64 43w)]; Lit (Word64 0x80000000000w)])
                                     (Lit (Word64 0xFFFFFFFFFFE00000w)) (Lit (Word64 0w))]])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)];
                                            Lit (Word64 0x7FFFFw)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                                   Lit (Word64 0x5400000000000000w)]])
                            (Con (SOME (Short «Badcode»))
                               [Con (SOME (Short «::»))
                                  [Lit (Char #"B");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"r");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"a");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"n");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"c");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"h");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"C");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"o");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"n");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"d");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"i");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"t");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"i");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"o");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"n");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"a");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"l");
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]]))) -/
def arm8_enc_jumpcmp_equal_reg_v : v :=
  Closure (merge_env arm8Prog_env_28 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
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
                      [Lit (Word8 (n2w 235)),
                        Mat
                          (If
                            (App (ast.Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                    Lit (Word64 (n2w 18446744073709551612))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.Add (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v4")))],
                                                    Lit (Word64 (n2w 18446744073709551612))],
                                                Lit (Word64 (n2w 2))],
                                            Lit (Word64 (n2w 524287))],
                                        Lit (Word64 (n2w 2))],
                                    If
                                      (App (ast.Test ast.Equal (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v4")))],
                                                          Lit (Word64 (n2w 18446744073709551612))],
                                                      Lit (Word64 (n2w 20))],
                                                  Lit (Word64 (n2w 1))],
                                              Lit (Word64 (n2w 43))],
                                          Lit (Word64 (n2w 8796093022208))])
                                      (Lit (Word64 (n2w 18446744073707454464))) (Lit (Word64 (n2w 0)))]])
                            (Con (some («namespace».Short (implode (lit "Arm8"))))
                              [App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.Add (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v4")))],
                                                        Lit (Word64 (n2w 18446744073709551612))],
                                                    Lit (Word64 (n2w 2))],
                                                Lit (Word64 (n2w 524287))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 5))],
                                    Lit (Word64 (n2w 6052837899185946624))]])
                            (Con (some («namespace».Short (implode (lit "Badcode"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 66)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 114)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 97)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 110)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 99)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 104)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 67)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 111)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 110)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 100)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 105)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 116)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 105)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 111)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 110)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit (ast.Char (CHR 97)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 108)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]]]]]]]]]]]]]]]]]))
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
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]]])))

/- HOL4: arm8Prog_env_29 = write «arm8_enc_jumpcmp_equal_reg» arm8_enc_jumpcmp_equal_reg_v arm8Prog_env_28 -/
def arm8Prog_env_29 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_equal_reg")) arm8_enc_jumpcmp_equal_reg_v arm8Prog_env_28

/- HOL4: arm8_enc_jump_v =
  Closure (merge_env arm8Prog_env_29 (merge_env arm7Prog_env_79 init_env)) «v3»
    (Mat
       (If
          (App (Test Equal (WordT W64))
             [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
              App (Arith Or (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                   [App (Arith And (WordT W64))
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 2w)]; Lit (Word64 0x3FFFFFFw)];
                    Lit (Word64 2w)];
                 If
                   (App (Test Equal (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 27w)]; Lit (Word64 1w)];
                          Lit (Word64 36w)]; Lit (Word64 0x1000000000w)]) (Lit (Word64 0xFFFFFFFFF0000000w))
                   (Lit (Word64 0w))]])
          (Con (SOME (Short «Arm8»))
             [App (Arith Or (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                   [App (Arith And (WordT W64))
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 2w)]; Lit (Word64 0x3FFFFFFw)];
                    Lit (Word64 32w)]; Lit (Word64 0x1400000000000000w)]])
          (Con (SOME (Short «Badcode»))
             [Con (SOME (Short «::»))
                [Lit (Char #"B");
                 Con (SOME (Short «::»))
                   [Lit (Char #"r");
                    Con (SOME (Short «::»))
                      [Lit (Char #"a");
                       Con (SOME (Short «::»))
                         [Lit (Char #"n");
                          Con (SOME (Short «::»))
                            [Lit (Char #"c");
                             Con (SOME (Short «::»))
                               [Lit (Char #"h");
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
                                                          [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]))
       [(Pcon (SOME (Short «Arm8»)) [Pvar «v1»],
         Con (SOME (Short «::»))
           [App (Arith (Shift Lsl) (WordT W8))
              [App (FromTo IntT (WordT W8))
                 [App (FromTo (WordT W64) IntT)
                    [App (Arith (Shift Lsr) (WordT W64))
                       [App (Arith And (WordT W64))
                          [App (Arith (Shift Lsl) (WordT W64))
                             [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 32w)];
                              Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
            Con (SOME (Short «::»))
              [App (Arith (Shift Lsl) (WordT W8))
                 [App (FromTo IntT (WordT W8))
                    [App (FromTo (WordT W64) IntT)
                       [App (Arith (Shift Lsr) (WordT W64))
                          [App (Arith And (WordT W64))
                             [App (Arith (Shift Lsl) (WordT W64))
                                [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 40w)];
                                 Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
               Con (SOME (Short «::»))
                 [App (Arith (Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                       [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                             [App (Arith And (WordT W64))
                                [App (Arith (Shift Lsl) (WordT W64))
                                   [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 48w)];
                                    Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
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
                 [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]) -/
def arm8_enc_jump_v : v :=
  Closure (merge_env arm8Prog_env_29 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v3"))
    (Mat
      (If
        (App (ast.Test ast.Equal (WordT W64))
          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
            App (ast.Arith ast.Or (WordT W64))
              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word64 (n2w 2))],
                        Lit (Word64 (n2w 67108863))],
                    Lit (Word64 (n2w 2))],
                If
                  (App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                  Lit (Word64 (n2w 27))],
                              Lit (Word64 (n2w 1))],
                          Lit (Word64 (n2w 36))],
                      Lit (Word64 (n2w 68719476736))])
                  (Lit (Word64 (n2w 18446744073441116160))) (Lit (Word64 (n2w 0)))]])
        (Con (some («namespace».Short (implode (lit "Arm8"))))
          [App (ast.Arith ast.Or (WordT W64))
              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word64 (n2w 2))],
                        Lit (Word64 (n2w 67108863))],
                    Lit (Word64 (n2w 32))],
                Lit (Word64 (n2w 1441151880758558720))]])
        (Con (some («namespace».Short (implode (lit "Badcode"))))
          [Con (some («namespace».Short (implode (lit "::"))))
              [Lit (ast.Char (CHR 66)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (ast.Char (CHR 114)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 97)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 110)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 99)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 104)),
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
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 116)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 101)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]]]]]]]]]]]]]]))
      [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 32))],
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
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 48))],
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
                        [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])

/- HOL4: arm8Prog_env_30 = write «arm8_enc_jump» arm8_enc_jump_v arm8Prog_env_29 -/
def arm8Prog_env_30 : sem_env v := write (implode (lit "arm8_enc_jump")) arm8_enc_jump_v arm8Prog_env_29

/- HOL4: arm8_enc_jumpreg_v =
  Closure (merge_env arm8Prog_env_30 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Con (SOME (Short «::»))
       [App (Arith (Shift Lsl) (WordT W8))
          [App (Arith (Shift Lsr) (WordT W8))
             [App (Arith And (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                 Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
        Con (SOME (Short «::»))
          [App (Arith (Shift Lsr) (WordT W8))
             [App (Arith And (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                    Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)];
           Con (SOME (Short «::»))
             [Lit (Word8 31w); Con (SOME (Short «::»)) [Lit (Word8 214w); Con (SOME (Short «[]»)) []]]]]) -/
def arm8_enc_jumpreg_v : v :=
  Closure (merge_env arm8Prog_env_30 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 56))],
                Lit (Word8 (n2w 3))],
            Lit (Word8 (n2w 5))],
        Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 6))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 24))],
                Lit (Word8 (n2w 3))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 31)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 214)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])

/- HOL4: arm8Prog_env_31 = write «arm8_enc_jumpreg» arm8_enc_jumpreg_v arm8Prog_env_30 -/
def arm8Prog_env_31 : sem_env v := write (implode (lit "arm8_enc_jumpreg")) arm8_enc_jumpreg_v arm8Prog_env_30

/- HOL4: arm8_enc_mem_store_v =
  Closure (merge_env arm8Prog_env_31 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (If
             (Log Andalso
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                       App (Arith Or (WordT W64))
                         [If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                      Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                            (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                          App (Arith And (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]]])
                (If
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                          Lit (Word64 1w)]])
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 3w)];
                                Lit (Word64 4095w)]; Lit (Word64 3w)]]])
                   (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))
             (If
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                       Lit (Word64 1w)]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 0xFFFFFFFFFFFFFF01w)]];
                             Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0x9100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFF01w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x9140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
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
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 243w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 248w); Con (SOME (Short «[]»)) []]]]]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (Arith Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                         App (FromTo (WordT W64) IntT)
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                   Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (Arith Mul IntT)
                                                 [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                  App (FromTo (WordT W64) IntT)
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                            Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0xD100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                            App (FromTo (WordT W64) IntT)
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                      Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0xD140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
                      [(Pcon (SOME (Short «Arm8»)) [Pvar «v3»],
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64)) [Var (Short «v3»); Lit (Word64 0xFF00000000w)];
                                       Lit (Word64 32w)]]]; Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 40w)];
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
                                                     [Var (Short «v3»); Lit (Word64 48w)]; Lit (Word64 32w)];
                                                Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [Var (Short «v3»); Lit (Word64 56w)]; Lit (Word64 32w)];
                                                   Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                    Con (SOME (Short «[]»)) []]]]]);
                       (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w);
                              Con (SOME (Short «::»))
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 3w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 16w); Con (SOME (Short «::»)) [Lit (Word8 248w); Con (SOME (Short «[]»)) []]]]]]))
             (Mat
                (If
                   (Log Andalso
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                             Lit (Word64 1w)]])
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 3w)];
                                Lit (Word64 4095w)]; Lit (Word64 3w)]]))
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 3w)];
                                   Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 5w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 0xF900000000000000w)]]]])
                   (If
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith Or (WordT W64))
                            [If
                               (App (Test Equal (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                         Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                               (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                             App (Arith And (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]])
                      (Con (SOME (Short «Arm8»))
                         [App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)];
                                   Lit (Word64 32w)]; Lit (Word64 12w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 0xF800000000000000w)]]]])
                      (Con (SOME (Short «Badcode»))
                         [Con (SOME (Short «::»))
                            [Lit (Char #"L");
                             Con (SOME (Short «::»))
                               [Lit (Char #"o");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"a");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"d");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"S");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"t");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"o");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"r");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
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
                                                                                Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])))
                [(Pcon (SOME (Short «Arm8»)) [Pvar «v5»],
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFF00000000w)];
                                 Lit (Word64 32w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 40w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v6»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])))) -/
def arm8_enc_mem_store_v : v :=
  Closure (merge_env arm8Prog_env_31 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (If
          (Log Andalso
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]]])
            (If
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                              Lit (Word64 (n2w 63))],
                          Lit (Word64 (n2w 1))],
                      Lit (Word64 (n2w 1))]])
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 3))],
                              Lit (Word64 (n2w 4095))],
                          Lit (Word64 (n2w 3))]]])
              (App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))
          (If
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 63))],
                        Lit (Word64 (n2w 1))],
                    Lit (Word64 (n2w 1))]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 18446744073709551361))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))],
                                            Lit (Word64 (n2w 18446744073709551361))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 10448351247168700416))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 18446744073709551361))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v9")))],
                                                  Lit (Word64 (n2w 18446744073709551361))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 10466365645678182400))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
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
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 243)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 15)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 248)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64))
                                  [App (ast.Arith ast.Mul IntT)
                                      [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                        App (FromTo (WordT W64) IntT)
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))]]]],
                                Lit (Word64 (n2w 18446744073709551360))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (ast.Arith ast.Mul IntT)
                                                  [App (FromTo (WordT W64) IntT)
                                                      [Lit (Word64 (n2w 18446744073709551615))],
                                                    App (FromTo (WordT W64) IntT)
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v9")))]]]],
                                            Lit (Word64 (n2w 18446744073709551360))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 15060037265596088320))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                    [App (ast.Arith ast.Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                          App (FromTo (WordT W64) IntT)
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                  Lit (Word64 (n2w 18446744073709551360))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [App (ast.Arith ast.Mul IntT)
                                                        [App (FromTo (WordT W64) IntT)
                                                            [Lit (Word64 (n2w 18446744073709551615))],
                                                          App (FromTo (WordT W64) IntT)
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                                  Lit (Word64 (n2w 18446744073709551360))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 15078051664105570304))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
                  [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v3"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                        [Ident («namespace».Short (implode (lit "v3"))),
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
                                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 3)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 16)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 248)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))
          (Mat
            (If
              (Log Andalso
                (App (ast.Arith ast.Not BoolT)
                  [App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 63))],
                            Lit (Word64 (n2w 1))],
                        Lit (Word64 (n2w 1))]])
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 3))],
                            Lit (Word64 (n2w 4095))],
                        Lit (Word64 (n2w 3))]]))
              (Con (some («namespace».Short (implode (lit "Arm8"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                      Lit (Word64 (n2w 3))],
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
                                                        [Ident («namespace».Short (implode (lit "v8")))],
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
                                                        [Ident («namespace».Short (implode (lit "v7")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))]]],
                                      Lit (Word64 (n2w 3))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 17942340915444056064))]]]])
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]])
                (Con (some («namespace».Short (implode (lit "Arm8"))))
                  [App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                    Lit (Word64 (n2w 511))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 12))],
                        App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (FromTo (WordT W8) IntT)
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v8")))],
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 17870283321406128128))]]]])
                (Con (some («namespace».Short (implode (lit "Badcode"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 76)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 111)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 97)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 100)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 83)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 116)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 111)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 114)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 101)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 73)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 109)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 109)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 101)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 100)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 105)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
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
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]]]]]])))
            [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v5"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                  [Ident («namespace».Short (implode (lit "v5"))),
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
                                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                          [Ident («namespace».Short (implode (lit "v5"))),
                                                            Lit (Word64 (n2w 56))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 1095216660480))],
                                                Lit (Word64 (n2w 32))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]))))

/- HOL4: arm8Prog_env_32 = write «arm8_enc_mem_store» arm8_enc_mem_store_v arm8Prog_env_31 -/
def arm8Prog_env_32 : sem_env v :=
  write (implode (lit "arm8_enc_mem_store")) arm8_enc_mem_store_v arm8Prog_env_31

/- HOL4: arm8_enc_mem_store8_v =
  Closure (merge_env arm8Prog_env_32 (merge_env arm7Prog_env_79 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Mat
             (If
                (Log Andalso
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                          Lit (Word64 1w)]])
                   (App (Test Equal (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                       App (Arith And (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 4095w)]]))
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
                             Lit (Word64 0x3900000000000000w)]]]])
                (If
                   (App (Test Equal (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                       App (Arith Or (WordT W64))
                         [If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 8w)];
                                      Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                            (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                          App (Arith And (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 511w)]]])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 511w)];
                                Lit (Word64 32w)]; Lit (Word64 12w)];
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
                                Lit (Word64 0x3800000000000000w)]]]])
                   (Con (SOME (Short «Badcode»))
                      [Con (SOME (Short «::»))
                         [Lit (Char #"L");
                          Con (SOME (Short «::»))
                            [Lit (Char #"o");
                             Con (SOME (Short «::»))
                               [Lit (Char #"a");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"d");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"S");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"t");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"o");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"r");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"e");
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
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])))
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
def arm8_enc_mem_store8_v : v :=
  Closure (merge_env arm8Prog_env_32 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Mat
          (If
            (Log Andalso
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                              Lit (Word64 (n2w 63))],
                          Lit (Word64 (n2w 1))],
                      Lit (Word64 (n2w 1))]])
              (App (ast.Test ast.Equal (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                  App (ast.Arith ast.And (WordT W64))
                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                      Lit (Word64 (n2w 4095))]]))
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
                            Lit (Word64 (n2w 4107282860161892352))]]]])
            (If
              (App (ast.Test ast.Equal (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                  App (ast.Arith ast.Or (WordT W64))
                    [If
                        (App (ast.Test ast.Equal (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                        Lit (Word64 (n2w 8))],
                                    Lit (Word64 (n2w 1))],
                                Lit (Word64 (n2w 55))],
                            Lit (Word64 (n2w 36028797018963968))])
                        (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                      App (ast.Arith ast.And (WordT W64))
                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                          Lit (Word64 (n2w 511))]]])
              (Con (some («namespace».Short (implode (lit "Arm8"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                  Lit (Word64 (n2w 511))],
                              Lit (Word64 (n2w 32))],
                          Lit (Word64 (n2w 12))],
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
                              Lit (Word64 (n2w 4035225266123964416))]]]])
              (Con (some («namespace».Short (implode (lit "Badcode"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 76)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 111)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 97)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 100)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 83)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 116)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 111)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 114)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 101)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 73)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 109)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 109)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 101)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 100)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 105)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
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
                                                                                                (implode (lit "[]"))))
                                                                                            []]]]]]]]]]]]]]]]]]]])))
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

/- HOL4: arm8Prog_env_33 = write «arm8_enc_mem_store8» arm8_enc_mem_store8_v arm8Prog_env_32 -/
def arm8Prog_env_33 : sem_env v :=
  write (implode (lit "arm8_enc_mem_store8")) arm8_enc_mem_store8_v arm8Prog_env_32

/- HOL4: arm8_enc_mem_store16_v =
  Closure (merge_env arm8Prog_env_33 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (If
             (Log Andalso
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                       App (Arith Or (WordT W64))
                         [If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                      Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                            (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                          App (Arith And (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]]])
                (If
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                          Lit (Word64 1w)]])
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 1w)];
                                Lit (Word64 4095w)]; Lit (Word64 1w)]]])
                   (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))
             (If
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                       Lit (Word64 1w)]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 0xFFFFFFFFFFFFFF01w)]];
                             Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0x9100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFF01w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x9140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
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
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 243w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 120w); Con (SOME (Short «[]»)) []]]]]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (Arith Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                         App (FromTo (WordT W64) IntT)
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                   Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (Arith Mul IntT)
                                                 [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                  App (FromTo (WordT W64) IntT)
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                            Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0xD100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                            App (FromTo (WordT W64) IntT)
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                      Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0xD140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
                      [(Pcon (SOME (Short «Arm8»)) [Pvar «v3»],
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64)) [Var (Short «v3»); Lit (Word64 0xFF00000000w)];
                                       Lit (Word64 32w)]]]; Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 40w)];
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
                                                     [Var (Short «v3»); Lit (Word64 48w)]; Lit (Word64 32w)];
                                                Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [Var (Short «v3»); Lit (Word64 56w)]; Lit (Word64 32w)];
                                                   Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                    Con (SOME (Short «[]»)) []]]]]);
                       (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w);
                              Con (SOME (Short «::»))
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 3w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 16w); Con (SOME (Short «::»)) [Lit (Word8 120w); Con (SOME (Short «[]»)) []]]]]]))
             (Mat
                (If
                   (Log Andalso
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                             Lit (Word64 1w)]])
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 1w)];
                                Lit (Word64 4095w)]; Lit (Word64 1w)]]))
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 1w)];
                                   Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 5w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 0x7900000000000000w)]]]])
                   (If
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith Or (WordT W64))
                            [If
                               (App (Test Equal (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                         Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                               (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                             App (Arith And (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]])
                      (Con (SOME (Short «Arm8»))
                         [App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)];
                                   Lit (Word64 32w)]; Lit (Word64 12w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 0x7800000000000000w)]]]])
                      (Con (SOME (Short «Badcode»))
                         [Con (SOME (Short «::»))
                            [Lit (Char #"L");
                             Con (SOME (Short «::»))
                               [Lit (Char #"o");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"a");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"d");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"S");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"t");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"o");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"r");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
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
                                                                                Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])))
                [(Pcon (SOME (Short «Arm8»)) [Pvar «v5»],
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFF00000000w)];
                                 Lit (Word64 32w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 40w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v6»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])))) -/
def arm8_enc_mem_store16_v : v :=
  Closure (merge_env arm8Prog_env_33 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (If
          (Log Andalso
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]]])
            (If
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                              Lit (Word64 (n2w 63))],
                          Lit (Word64 (n2w 1))],
                      Lit (Word64 (n2w 1))]])
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 1))],
                              Lit (Word64 (n2w 4095))],
                          Lit (Word64 (n2w 1))]]])
              (App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))
          (If
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 63))],
                        Lit (Word64 (n2w 1))],
                    Lit (Word64 (n2w 1))]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 18446744073709551361))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))],
                                            Lit (Word64 (n2w 18446744073709551361))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 10448351247168700416))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 18446744073709551361))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v9")))],
                                                  Lit (Word64 (n2w 18446744073709551361))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 10466365645678182400))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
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
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 243)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 15)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 120)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64))
                                  [App (ast.Arith ast.Mul IntT)
                                      [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                        App (FromTo (WordT W64) IntT)
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))]]]],
                                Lit (Word64 (n2w 18446744073709551360))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (ast.Arith ast.Mul IntT)
                                                  [App (FromTo (WordT W64) IntT)
                                                      [Lit (Word64 (n2w 18446744073709551615))],
                                                    App (FromTo (WordT W64) IntT)
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v9")))]]]],
                                            Lit (Word64 (n2w 18446744073709551360))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 15060037265596088320))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                    [App (ast.Arith ast.Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                          App (FromTo (WordT W64) IntT)
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                  Lit (Word64 (n2w 18446744073709551360))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [App (ast.Arith ast.Mul IntT)
                                                        [App (FromTo (WordT W64) IntT)
                                                            [Lit (Word64 (n2w 18446744073709551615))],
                                                          App (FromTo (WordT W64) IntT)
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                                  Lit (Word64 (n2w 18446744073709551360))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 15078051664105570304))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
                  [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v3"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                        [Ident («namespace».Short (implode (lit "v3"))),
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
                                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 3)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 16)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 120)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))
          (Mat
            (If
              (Log Andalso
                (App (ast.Arith ast.Not BoolT)
                  [App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 63))],
                            Lit (Word64 (n2w 1))],
                        Lit (Word64 (n2w 1))]])
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 1))],
                            Lit (Word64 (n2w 4095))],
                        Lit (Word64 (n2w 1))]]))
              (Con (some («namespace».Short (implode (lit "Arm8"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                      Lit (Word64 (n2w 1))],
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
                                                        [Ident («namespace».Short (implode (lit "v8")))],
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
                                                        [Ident («namespace».Short (implode (lit "v7")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))]]],
                                      Lit (Word64 (n2w 3))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 8718968878589280256))]]]])
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]])
                (Con (some («namespace».Short (implode (lit "Arm8"))))
                  [App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                    Lit (Word64 (n2w 511))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 12))],
                        App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (FromTo (WordT W8) IntT)
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v8")))],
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 8646911284551352320))]]]])
                (Con (some («namespace».Short (implode (lit "Badcode"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 76)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 111)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 97)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 100)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 83)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 116)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 111)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 114)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 101)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 73)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 109)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 109)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 101)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 100)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 105)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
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
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]]]]]])))
            [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v5"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                  [Ident («namespace».Short (implode (lit "v5"))),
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
                                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                          [Ident («namespace».Short (implode (lit "v5"))),
                                                            Lit (Word64 (n2w 56))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 1095216660480))],
                                                Lit (Word64 (n2w 32))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]))))

/- HOL4: arm8Prog_env_34 = write «arm8_enc_mem_store16» arm8_enc_mem_store16_v arm8Prog_env_33 -/
def arm8Prog_env_34 : sem_env v :=
  write (implode (lit "arm8_enc_mem_store16")) arm8_enc_mem_store16_v arm8Prog_env_33

/- HOL4: arm8_enc_mem_store32_v =
  Closure (merge_env arm8Prog_env_34 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (If
             (Log Andalso
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                       App (Arith Or (WordT W64))
                         [If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                      Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                            (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                          App (Arith And (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]]])
                (If
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                          Lit (Word64 1w)]])
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 2w)];
                                Lit (Word64 4095w)]; Lit (Word64 2w)]]])
                   (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))
             (If
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                       Lit (Word64 1w)]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 0xFFFFFFFFFFFFFF01w)]];
                             Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0x9100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFF01w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x9140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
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
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 243w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 184w); Con (SOME (Short «[]»)) []]]]]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (Arith Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                         App (FromTo (WordT W64) IntT)
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                   Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (Arith Mul IntT)
                                                 [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                  App (FromTo (WordT W64) IntT)
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                            Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0xD100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                            App (FromTo (WordT W64) IntT)
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                      Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0xD140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
                      [(Pcon (SOME (Short «Arm8»)) [Pvar «v3»],
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64)) [Var (Short «v3»); Lit (Word64 0xFF00000000w)];
                                       Lit (Word64 32w)]]]; Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 40w)];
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
                                                     [Var (Short «v3»); Lit (Word64 48w)]; Lit (Word64 32w)];
                                                Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [Var (Short «v3»); Lit (Word64 56w)]; Lit (Word64 32w)];
                                                   Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                    Con (SOME (Short «[]»)) []]]]]);
                       (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w);
                              Con (SOME (Short «::»))
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 3w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 16w); Con (SOME (Short «::»)) [Lit (Word8 184w); Con (SOME (Short «[]»)) []]]]]]))
             (Mat
                (If
                   (Log Andalso
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                             Lit (Word64 1w)]])
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 2w)];
                                Lit (Word64 4095w)]; Lit (Word64 2w)]]))
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 2w)];
                                   Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 5w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 0xB900000000000000w)]]]])
                   (If
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith Or (WordT W64))
                            [If
                               (App (Test Equal (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                         Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                               (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                             App (Arith And (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]])
                      (Con (SOME (Short «Arm8»))
                         [App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)];
                                   Lit (Word64 32w)]; Lit (Word64 12w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 0xB800000000000000w)]]]])
                      (Con (SOME (Short «Badcode»))
                         [Con (SOME (Short «::»))
                            [Lit (Char #"L");
                             Con (SOME (Short «::»))
                               [Lit (Char #"o");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"a");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"d");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"S");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"t");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"o");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"r");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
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
                                                                                Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])))
                [(Pcon (SOME (Short «Arm8»)) [Pvar «v5»],
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFF00000000w)];
                                 Lit (Word64 32w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 40w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v6»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])))) -/
def arm8_enc_mem_store32_v : v :=
  Closure (merge_env arm8Prog_env_34 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (If
          (Log Andalso
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]]])
            (If
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                              Lit (Word64 (n2w 63))],
                          Lit (Word64 (n2w 1))],
                      Lit (Word64 (n2w 1))]])
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 2))],
                              Lit (Word64 (n2w 4095))],
                          Lit (Word64 (n2w 2))]]])
              (App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))
          (If
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 63))],
                        Lit (Word64 (n2w 1))],
                    Lit (Word64 (n2w 1))]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 18446744073709551361))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))],
                                            Lit (Word64 (n2w 18446744073709551361))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 10448351247168700416))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 18446744073709551361))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v9")))],
                                                  Lit (Word64 (n2w 18446744073709551361))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 10466365645678182400))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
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
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 243)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 15)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 184)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64))
                                  [App (ast.Arith ast.Mul IntT)
                                      [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                        App (FromTo (WordT W64) IntT)
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))]]]],
                                Lit (Word64 (n2w 18446744073709551360))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (ast.Arith ast.Mul IntT)
                                                  [App (FromTo (WordT W64) IntT)
                                                      [Lit (Word64 (n2w 18446744073709551615))],
                                                    App (FromTo (WordT W64) IntT)
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v9")))]]]],
                                            Lit (Word64 (n2w 18446744073709551360))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 15060037265596088320))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                    [App (ast.Arith ast.Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                          App (FromTo (WordT W64) IntT)
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                  Lit (Word64 (n2w 18446744073709551360))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [App (ast.Arith ast.Mul IntT)
                                                        [App (FromTo (WordT W64) IntT)
                                                            [Lit (Word64 (n2w 18446744073709551615))],
                                                          App (FromTo (WordT W64) IntT)
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                                  Lit (Word64 (n2w 18446744073709551360))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 15078051664105570304))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
                  [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v3"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                        [Ident («namespace».Short (implode (lit "v3"))),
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
                                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 3)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 16)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 184)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))
          (Mat
            (If
              (Log Andalso
                (App (ast.Arith ast.Not BoolT)
                  [App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 63))],
                            Lit (Word64 (n2w 1))],
                        Lit (Word64 (n2w 1))]])
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 2))],
                            Lit (Word64 (n2w 4095))],
                        Lit (Word64 (n2w 2))]]))
              (Con (some («namespace».Short (implode (lit "Arm8"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                      Lit (Word64 (n2w 2))],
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
                                                        [Ident («namespace».Short (implode (lit "v8")))],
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
                                                        [Ident («namespace».Short (implode (lit "v7")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))]]],
                                      Lit (Word64 (n2w 3))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 13330654897016668160))]]]])
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]])
                (Con (some («namespace».Short (implode (lit "Arm8"))))
                  [App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                    Lit (Word64 (n2w 511))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 12))],
                        App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (FromTo (WordT W8) IntT)
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v8")))],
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 13258597302978740224))]]]])
                (Con (some («namespace».Short (implode (lit "Badcode"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 76)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 111)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 97)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 100)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 83)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 116)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 111)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 114)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 101)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 73)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 109)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 109)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 101)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 100)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 105)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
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
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]]]]]])))
            [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v5"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                  [Ident («namespace».Short (implode (lit "v5"))),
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
                                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                          [Ident («namespace».Short (implode (lit "v5"))),
                                                            Lit (Word64 (n2w 56))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 1095216660480))],
                                                Lit (Word64 (n2w 32))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]))))

/- HOL4: arm8Prog_env_35 = write «arm8_enc_mem_store32» arm8_enc_mem_store32_v arm8Prog_env_34 -/
def arm8Prog_env_35 : sem_env v :=
  write (implode (lit "arm8_enc_mem_store32")) arm8_enc_mem_store32_v arm8Prog_env_34

/- HOL4: arm8_enc_mem_load_v =
  Closure (merge_env arm8Prog_env_35 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (If
             (Log Andalso
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                       App (Arith Or (WordT W64))
                         [If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                      Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                            (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                          App (Arith And (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]]])
                (If
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                          Lit (Word64 1w)]])
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 3w)];
                                Lit (Word64 4095w)]; Lit (Word64 3w)]]])
                   (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))
             (If
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                       Lit (Word64 1w)]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 0xFFFFFFFFFFFFFF01w)]];
                             Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0x9100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFF01w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x9140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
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
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 243w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 79w); Con (SOME (Short «::»)) [Lit (Word8 248w); Con (SOME (Short «[]»)) []]]]]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (Arith Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                         App (FromTo (WordT W64) IntT)
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                   Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (Arith Mul IntT)
                                                 [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                  App (FromTo (WordT W64) IntT)
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                            Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0xD100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                            App (FromTo (WordT W64) IntT)
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                      Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0xD140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
                      [(Pcon (SOME (Short «Arm8»)) [Pvar «v3»],
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64)) [Var (Short «v3»); Lit (Word64 0xFF00000000w)];
                                       Lit (Word64 32w)]]]; Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 40w)];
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
                                                     [Var (Short «v3»); Lit (Word64 48w)]; Lit (Word64 32w)];
                                                Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [Var (Short «v3»); Lit (Word64 56w)]; Lit (Word64 32w)];
                                                   Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                    Con (SOME (Short «[]»)) []]]]]);
                       (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w);
                              Con (SOME (Short «::»))
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 3w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 80w); Con (SOME (Short «::»)) [Lit (Word8 248w); Con (SOME (Short «[]»)) []]]]]]))
             (Mat
                (If
                   (Log Andalso
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                             Lit (Word64 1w)]])
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 3w)];
                                Lit (Word64 4095w)]; Lit (Word64 3w)]]))
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 3w)];
                                   Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 5w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 0xF940000000000000w)]]]])
                   (If
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith Or (WordT W64))
                            [If
                               (App (Test Equal (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                         Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                               (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                             App (Arith And (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]])
                      (Con (SOME (Short «Arm8»))
                         [App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)];
                                   Lit (Word64 32w)]; Lit (Word64 12w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 0xF840000000000000w)]]]])
                      (Con (SOME (Short «Badcode»))
                         [Con (SOME (Short «::»))
                            [Lit (Char #"L");
                             Con (SOME (Short «::»))
                               [Lit (Char #"o");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"a");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"d");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"S");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"t");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"o");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"r");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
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
                                                                                Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])))
                [(Pcon (SOME (Short «Arm8»)) [Pvar «v5»],
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFF00000000w)];
                                 Lit (Word64 32w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 40w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v6»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])))) -/
def arm8_enc_mem_load_v : v :=
  Closure (merge_env arm8Prog_env_35 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (If
          (Log Andalso
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]]])
            (If
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                              Lit (Word64 (n2w 63))],
                          Lit (Word64 (n2w 1))],
                      Lit (Word64 (n2w 1))]])
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 3))],
                              Lit (Word64 (n2w 4095))],
                          Lit (Word64 (n2w 3))]]])
              (App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))
          (If
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 63))],
                        Lit (Word64 (n2w 1))],
                    Lit (Word64 (n2w 1))]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 18446744073709551361))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))],
                                            Lit (Word64 (n2w 18446744073709551361))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 10448351247168700416))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 18446744073709551361))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v9")))],
                                                  Lit (Word64 (n2w 18446744073709551361))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 10466365645678182400))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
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
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 243)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 79)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 248)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64))
                                  [App (ast.Arith ast.Mul IntT)
                                      [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                        App (FromTo (WordT W64) IntT)
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))]]]],
                                Lit (Word64 (n2w 18446744073709551360))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (ast.Arith ast.Mul IntT)
                                                  [App (FromTo (WordT W64) IntT)
                                                      [Lit (Word64 (n2w 18446744073709551615))],
                                                    App (FromTo (WordT W64) IntT)
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v9")))]]]],
                                            Lit (Word64 (n2w 18446744073709551360))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 15060037265596088320))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                    [App (ast.Arith ast.Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                          App (FromTo (WordT W64) IntT)
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                  Lit (Word64 (n2w 18446744073709551360))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [App (ast.Arith ast.Mul IntT)
                                                        [App (FromTo (WordT W64) IntT)
                                                            [Lit (Word64 (n2w 18446744073709551615))],
                                                          App (FromTo (WordT W64) IntT)
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                                  Lit (Word64 (n2w 18446744073709551360))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 15078051664105570304))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
                  [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v3"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                        [Ident («namespace».Short (implode (lit "v3"))),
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
                                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 3)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 80)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 248)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))
          (Mat
            (If
              (Log Andalso
                (App (ast.Arith ast.Not BoolT)
                  [App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 63))],
                            Lit (Word64 (n2w 1))],
                        Lit (Word64 (n2w 1))]])
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 3))],
                            Lit (Word64 (n2w 4095))],
                        Lit (Word64 (n2w 3))]]))
              (Con (some («namespace».Short (implode (lit "Arm8"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                      Lit (Word64 (n2w 3))],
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
                                                        [Ident («namespace».Short (implode (lit "v8")))],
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
                                                        [Ident («namespace».Short (implode (lit "v7")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))]]],
                                      Lit (Word64 (n2w 3))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 17960355313953538048))]]]])
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]])
                (Con (some («namespace».Short (implode (lit "Arm8"))))
                  [App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                    Lit (Word64 (n2w 511))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 12))],
                        App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (FromTo (WordT W8) IntT)
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v8")))],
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 17888297719915610112))]]]])
                (Con (some («namespace».Short (implode (lit "Badcode"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 76)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 111)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 97)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 100)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 83)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 116)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 111)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 114)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 101)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 73)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 109)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 109)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 101)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 100)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 105)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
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
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]]]]]])))
            [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v5"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                  [Ident («namespace».Short (implode (lit "v5"))),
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
                                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                          [Ident («namespace».Short (implode (lit "v5"))),
                                                            Lit (Word64 (n2w 56))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 1095216660480))],
                                                Lit (Word64 (n2w 32))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]))))

/- HOL4: arm8Prog_env_36 = write «arm8_enc_mem_load» arm8_enc_mem_load_v arm8Prog_env_35 -/
def arm8Prog_env_36 : sem_env v :=
  write (implode (lit "arm8_enc_mem_load")) arm8_enc_mem_load_v arm8Prog_env_35

/- HOL4: arm8_enc_mem_load8_v =
  Closure (merge_env arm8Prog_env_36 (merge_env arm7Prog_env_79 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Mat
             (If
                (Log Andalso
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                          Lit (Word64 1w)]])
                   (App (Test Equal (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                       App (Arith And (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 4095w)]]))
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
                             Lit (Word64 0x3940000000000000w)]]]])
                (If
                   (App (Test Equal (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                       App (Arith Or (WordT W64))
                         [If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 8w)];
                                      Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                            (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                          App (Arith And (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 511w)]]])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 511w)];
                                Lit (Word64 32w)]; Lit (Word64 12w)];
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
                                Lit (Word64 0x3840000000000000w)]]]])
                   (Con (SOME (Short «Badcode»))
                      [Con (SOME (Short «::»))
                         [Lit (Char #"L");
                          Con (SOME (Short «::»))
                            [Lit (Char #"o");
                             Con (SOME (Short «::»))
                               [Lit (Char #"a");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"d");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"S");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"t");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"o");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"r");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"e");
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
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])))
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
def arm8_enc_mem_load8_v : v :=
  Closure (merge_env arm8Prog_env_36 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Mat
          (If
            (Log Andalso
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                              Lit (Word64 (n2w 63))],
                          Lit (Word64 (n2w 1))],
                      Lit (Word64 (n2w 1))]])
              (App (ast.Test ast.Equal (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                  App (ast.Arith ast.And (WordT W64))
                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                      Lit (Word64 (n2w 4095))]]))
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
                            Lit (Word64 (n2w 4125297258671374336))]]]])
            (If
              (App (ast.Test ast.Equal (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                  App (ast.Arith ast.Or (WordT W64))
                    [If
                        (App (ast.Test ast.Equal (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                        Lit (Word64 (n2w 8))],
                                    Lit (Word64 (n2w 1))],
                                Lit (Word64 (n2w 55))],
                            Lit (Word64 (n2w 36028797018963968))])
                        (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                      App (ast.Arith ast.And (WordT W64))
                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                          Lit (Word64 (n2w 511))]]])
              (Con (some («namespace».Short (implode (lit "Arm8"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                  Lit (Word64 (n2w 511))],
                              Lit (Word64 (n2w 32))],
                          Lit (Word64 (n2w 12))],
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
                              Lit (Word64 (n2w 4053239664633446400))]]]])
              (Con (some («namespace».Short (implode (lit "Badcode"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 76)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 111)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 97)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 100)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 83)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 116)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 111)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 114)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 101)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 73)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 109)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 109)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 101)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 100)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 105)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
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
                                                                                                (implode (lit "[]"))))
                                                                                            []]]]]]]]]]]]]]]]]]]])))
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

/- HOL4: arm8Prog_env_37 = write «arm8_enc_mem_load8» arm8_enc_mem_load8_v arm8Prog_env_36 -/
def arm8Prog_env_37 : sem_env v :=
  write (implode (lit "arm8_enc_mem_load8")) arm8_enc_mem_load8_v arm8Prog_env_36

/- HOL4: arm8_enc_mem_load16_v =
  Closure (merge_env arm8Prog_env_37 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (If
             (Log Andalso
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                       App (Arith Or (WordT W64))
                         [If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                      Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                            (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                          App (Arith And (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]]])
                (If
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                          Lit (Word64 1w)]])
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 1w)];
                                Lit (Word64 4095w)]; Lit (Word64 1w)]]])
                   (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))
             (If
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                       Lit (Word64 1w)]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 0xFFFFFFFFFFFFFF01w)]];
                             Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0x9100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFF01w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x9140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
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
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 243w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 79w); Con (SOME (Short «::»)) [Lit (Word8 120w); Con (SOME (Short «[]»)) []]]]]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (Arith Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                         App (FromTo (WordT W64) IntT)
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                   Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (Arith Mul IntT)
                                                 [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                  App (FromTo (WordT W64) IntT)
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                            Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0xD100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                            App (FromTo (WordT W64) IntT)
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                      Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0xD140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
                      [(Pcon (SOME (Short «Arm8»)) [Pvar «v3»],
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64)) [Var (Short «v3»); Lit (Word64 0xFF00000000w)];
                                       Lit (Word64 32w)]]]; Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 40w)];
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
                                                     [Var (Short «v3»); Lit (Word64 48w)]; Lit (Word64 32w)];
                                                Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [Var (Short «v3»); Lit (Word64 56w)]; Lit (Word64 32w)];
                                                   Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                    Con (SOME (Short «[]»)) []]]]]);
                       (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w);
                              Con (SOME (Short «::»))
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 3w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 80w); Con (SOME (Short «::»)) [Lit (Word8 120w); Con (SOME (Short «[]»)) []]]]]]))
             (Mat
                (If
                   (Log Andalso
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                             Lit (Word64 1w)]])
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 1w)];
                                Lit (Word64 4095w)]; Lit (Word64 1w)]]))
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 1w)];
                                   Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 5w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 0x7940000000000000w)]]]])
                   (If
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith Or (WordT W64))
                            [If
                               (App (Test Equal (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                         Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                               (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                             App (Arith And (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]])
                      (Con (SOME (Short «Arm8»))
                         [App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)];
                                   Lit (Word64 32w)]; Lit (Word64 12w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 0x7840000000000000w)]]]])
                      (Con (SOME (Short «Badcode»))
                         [Con (SOME (Short «::»))
                            [Lit (Char #"L");
                             Con (SOME (Short «::»))
                               [Lit (Char #"o");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"a");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"d");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"S");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"t");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"o");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"r");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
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
                                                                                Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])))
                [(Pcon (SOME (Short «Arm8»)) [Pvar «v5»],
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFF00000000w)];
                                 Lit (Word64 32w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 40w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v6»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])))) -/
def arm8_enc_mem_load16_v : v :=
  Closure (merge_env arm8Prog_env_37 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (If
          (Log Andalso
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]]])
            (If
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                              Lit (Word64 (n2w 63))],
                          Lit (Word64 (n2w 1))],
                      Lit (Word64 (n2w 1))]])
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 1))],
                              Lit (Word64 (n2w 4095))],
                          Lit (Word64 (n2w 1))]]])
              (App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))
          (If
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 63))],
                        Lit (Word64 (n2w 1))],
                    Lit (Word64 (n2w 1))]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 18446744073709551361))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))],
                                            Lit (Word64 (n2w 18446744073709551361))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 10448351247168700416))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 18446744073709551361))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v9")))],
                                                  Lit (Word64 (n2w 18446744073709551361))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 10466365645678182400))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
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
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 243)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 79)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 120)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64))
                                  [App (ast.Arith ast.Mul IntT)
                                      [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                        App (FromTo (WordT W64) IntT)
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))]]]],
                                Lit (Word64 (n2w 18446744073709551360))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (ast.Arith ast.Mul IntT)
                                                  [App (FromTo (WordT W64) IntT)
                                                      [Lit (Word64 (n2w 18446744073709551615))],
                                                    App (FromTo (WordT W64) IntT)
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v9")))]]]],
                                            Lit (Word64 (n2w 18446744073709551360))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 15060037265596088320))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                    [App (ast.Arith ast.Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                          App (FromTo (WordT W64) IntT)
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                  Lit (Word64 (n2w 18446744073709551360))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [App (ast.Arith ast.Mul IntT)
                                                        [App (FromTo (WordT W64) IntT)
                                                            [Lit (Word64 (n2w 18446744073709551615))],
                                                          App (FromTo (WordT W64) IntT)
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                                  Lit (Word64 (n2w 18446744073709551360))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 15078051664105570304))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
                  [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v3"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                        [Ident («namespace».Short (implode (lit "v3"))),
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
                                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 3)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 80)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 120)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))
          (Mat
            (If
              (Log Andalso
                (App (ast.Arith ast.Not BoolT)
                  [App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 63))],
                            Lit (Word64 (n2w 1))],
                        Lit (Word64 (n2w 1))]])
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 1))],
                            Lit (Word64 (n2w 4095))],
                        Lit (Word64 (n2w 1))]]))
              (Con (some («namespace».Short (implode (lit "Arm8"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                      Lit (Word64 (n2w 1))],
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
                                                        [Ident («namespace».Short (implode (lit "v8")))],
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
                                                        [Ident («namespace».Short (implode (lit "v7")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))]]],
                                      Lit (Word64 (n2w 3))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 8736983277098762240))]]]])
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]])
                (Con (some («namespace».Short (implode (lit "Arm8"))))
                  [App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                    Lit (Word64 (n2w 511))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 12))],
                        App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (FromTo (WordT W8) IntT)
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v8")))],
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 8664925683060834304))]]]])
                (Con (some («namespace».Short (implode (lit "Badcode"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 76)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 111)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 97)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 100)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 83)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 116)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 111)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 114)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 101)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 73)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 109)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 109)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 101)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 100)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 105)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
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
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]]]]]])))
            [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v5"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                  [Ident («namespace».Short (implode (lit "v5"))),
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
                                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                          [Ident («namespace».Short (implode (lit "v5"))),
                                                            Lit (Word64 (n2w 56))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 1095216660480))],
                                                Lit (Word64 (n2w 32))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]))))

/- HOL4: arm8Prog_env_38 = write «arm8_enc_mem_load16» arm8_enc_mem_load16_v arm8Prog_env_37 -/
def arm8Prog_env_38 : sem_env v :=
  write (implode (lit "arm8_enc_mem_load16")) arm8_enc_mem_load16_v arm8Prog_env_37

/- HOL4: arm8_enc_mem_load32_v =
  Closure (merge_env arm8Prog_env_38 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (If
             (Log Andalso
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                       App (Arith Or (WordT W64))
                         [If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                      Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                            (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                          App (Arith And (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]]])
                (If
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                          Lit (Word64 1w)]])
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 2w)];
                                Lit (Word64 4095w)]; Lit (Word64 2w)]]])
                   (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))
             (If
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                       Lit (Word64 1w)]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 0xFFFFFFFFFFFFFF01w)]];
                             Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0x9100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFF01w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF01w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x9140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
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
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 243w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 79w); Con (SOME (Short «::»)) [Lit (Word8 184w); Con (SOME (Short «[]»)) []]]]]])
                (App ListAppend
                   [Mat
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFF000w);
                                App (Arith Add (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (Arith Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                         App (FromTo (WordT W64) IntT)
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                   Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                         (Con (SOME (Short «Arm8»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (Arith Mul IntT)
                                                 [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                  App (FromTo (WordT W64) IntT)
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                            Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 4095w)]; Lit (Word64 32w)];
                                   Lit (Word64 10w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                      Lit (Word64 5w)]; Lit (Word64 0xD100001A00000000w)]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFF000FFFw);
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                            App (FromTo (WordT W64) IntT)
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                      Lit (Word64 0xFFFFFFFFFFFFFF00w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Arm8»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [App (FromTo (WordT W64) IntT) [Lit (Word64 0xFFFFFFFFFFFFFFFFw)];
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]]]];
                                                  Lit (Word64 0xFFFFFFFFFFFFFF00w)]; Lit (Word64 12w)];
                                            Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v8»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]]]; Lit (Word64 3w)];
                                            Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0xD140001A00000000w)]]])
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
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))
                      [(Pcon (SOME (Short «Arm8»)) [Pvar «v3»],
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64)) [Var (Short «v3»); Lit (Word64 0xFF00000000w)];
                                       Lit (Word64 32w)]]]; Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 40w)];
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
                                                     [Var (Short «v3»); Lit (Word64 48w)]; Lit (Word64 32w)];
                                                Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [Var (Short «v3»); Lit (Word64 56w)]; Lit (Word64 32w)];
                                                   Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                    Con (SOME (Short «[]»)) []]]]]);
                       (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w);
                              Con (SOME (Short «::»))
                                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]; Lit (Word8 64w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 3w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 80w); Con (SOME (Short «::»)) [Lit (Word8 184w); Con (SOME (Short «[]»)) []]]]]]))
             (Mat
                (If
                   (Log Andalso
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 63w)]; Lit (Word64 1w)];
                             Lit (Word64 1w)]])
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 2w)];
                                Lit (Word64 4095w)]; Lit (Word64 2w)]]))
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 2w)];
                                   Lit (Word64 4095w)]; Lit (Word64 32w)]; Lit (Word64 10w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 5w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT)
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                               Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                Lit (Word64 0xB940000000000000w)]]]])
                   (If
                      (App (Test Equal (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v9»)];
                          App (Arith Or (WordT W64))
                            [If
                               (App (Test Equal (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 8w)];
                                         Lit (Word64 1w)]; Lit (Word64 55w)]; Lit (Word64 0x80000000000000w)])
                               (Lit (Word64 0xFFFFFFFFFFFFFE00w)) (Lit (Word64 0w));
                             App (Arith And (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)]]])
                      (Con (SOME (Short «Arm8»))
                         [App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v9»)]; Lit (Word64 511w)];
                                   Lit (Word64 32w)]; Lit (Word64 12w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v8»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT)
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 0xB840000000000000w)]]]])
                      (Con (SOME (Short «Badcode»))
                         [Con (SOME (Short «::»))
                            [Lit (Char #"L");
                             Con (SOME (Short «::»))
                               [Lit (Char #"o");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"a");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"d");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"S");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"t");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"o");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"r");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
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
                                                                                Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])))
                [(Pcon (SOME (Short «Arm8»)) [Pvar «v5»],
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFF00000000w)];
                                 Lit (Word64 32w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 40w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v5»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v6»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])))) -/
def arm8_enc_mem_load32_v : v :=
  Closure (merge_env arm8Prog_env_38 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (If
          (Log Andalso
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]]])
            (If
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                              Lit (Word64 (n2w 63))],
                          Lit (Word64 (n2w 1))],
                      Lit (Word64 (n2w 1))]])
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 2))],
                              Lit (Word64 (n2w 4095))],
                          Lit (Word64 (n2w 2))]]])
              (App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))
          (If
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 63))],
                        Lit (Word64 (n2w 1))],
                    Lit (Word64 (n2w 1))]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 18446744073709551361))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))],
                                            Lit (Word64 (n2w 18446744073709551361))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 10448351247168700416))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word64 (n2w 18446744073709551361))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v9")))],
                                                  Lit (Word64 (n2w 18446744073709551361))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 10466365645678182400))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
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
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 243)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 79)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 184)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
            (App ListAppend
              [Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446744073709547520)),
                            App (ast.Arith ast.Add (WordT W64))
                              [App (FromTo IntT (WordT W64))
                                  [App (ast.Arith ast.Mul IntT)
                                      [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                        App (FromTo (WordT W64) IntT)
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v9")))]]]],
                                Lit (Word64 (n2w 18446744073709551360))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Arm8"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (ast.Arith ast.Mul IntT)
                                                  [App (FromTo (WordT W64) IntT)
                                                      [Lit (Word64 (n2w 18446744073709551615))],
                                                    App (FromTo (WordT W64) IntT)
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v9")))]]]],
                                            Lit (Word64 (n2w 18446744073709551360))],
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
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))]]],
                                            Lit (Word64 (n2w 3))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 5))],
                                Lit (Word64 (n2w 15060037265596088320))]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 18446744073692778495)),
                              App (ast.Arith ast.Add (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                    [App (ast.Arith ast.Mul IntT)
                                        [App (FromTo (WordT W64) IntT) [Lit (Word64 (n2w 18446744073709551615))],
                                          App (FromTo (WordT W64) IntT)
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                  Lit (Word64 (n2w 18446744073709551360))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Arm8"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [App (ast.Arith ast.Mul IntT)
                                                        [App (FromTo (WordT W64) IntT)
                                                            [Lit (Word64 (n2w 18446744073709551615))],
                                                          App (FromTo (WordT W64) IntT)
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v9")))]]]],
                                                  Lit (Word64 (n2w 18446744073709551360))],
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
                                                                [Ident («namespace».Short (implode (lit "v8")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))]]],
                                              Lit (Word64 (n2w 3))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 5))],
                                  Lit (Word64 (n2w 15078051664105570304))]]])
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
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]]])))
                  [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v3"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                        [Ident («namespace».Short (implode (lit "v3"))),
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
                                                            [Ident («namespace».Short (implode (lit "v3"))),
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
                                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 248))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 3)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 80)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 184)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))
          (Mat
            (If
              (Log Andalso
                (App (ast.Arith ast.Not BoolT)
                  [App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 63))],
                            Lit (Word64 (n2w 1))],
                        Lit (Word64 (n2w 1))]])
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                Lit (Word64 (n2w 2))],
                            Lit (Word64 (n2w 4095))],
                        Lit (Word64 (n2w 2))]]))
              (Con (some («namespace».Short (implode (lit "Arm8"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                      Lit (Word64 (n2w 2))],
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
                                                        [Ident («namespace».Short (implode (lit "v8")))],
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
                                                        [Ident («namespace».Short (implode (lit "v7")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 248))]]],
                                      Lit (Word64 (n2w 3))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 13348669295526150144))]]]])
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                    App (ast.Arith ast.Or (WordT W64))
                      [If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 1))],
                                  Lit (Word64 (n2w 55))],
                              Lit (Word64 (n2w 36028797018963968))])
                          (Lit (Word64 (n2w 18446744073709551104))) (Lit (Word64 (n2w 0))),
                        App (ast.Arith ast.And (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                            Lit (Word64 (n2w 511))]]])
                (Con (some («namespace».Short (implode (lit "Arm8"))))
                  [App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v9")))],
                                    Lit (Word64 (n2w 511))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 12))],
                        App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (FromTo (WordT W8) IntT)
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v8")))],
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 13276611701488222208))]]]])
                (Con (some («namespace».Short (implode (lit "Badcode"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 76)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 111)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 97)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 100)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 83)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 116)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 111)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 114)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 101)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 73)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 109)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 109)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 101)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 100)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 105)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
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
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]]]]]])))
            [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v5"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                  [Ident («namespace».Short (implode (lit "v5"))),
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
                                                      [Ident («namespace».Short (implode (lit "v5"))),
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
                                                          [Ident («namespace».Short (implode (lit "v5"))),
                                                            Lit (Word64 (n2w 56))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 1095216660480))],
                                                Lit (Word64 (n2w 32))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]))))

/- HOL4: arm8Prog_env_39 = write «arm8_enc_mem_load32» arm8_enc_mem_load32_v arm8Prog_env_38 -/
def arm8Prog_env_39 : sem_env v :=
  write (implode (lit "arm8_enc_mem_load32")) arm8_enc_mem_load32_v arm8Prog_env_38

/- HOL4: arm8_enc_arith_suboverflow_v =
  Closure (merge_env arm8Prog_env_39 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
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
                          Lit (Word8 3w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 235w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                      Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 224w)];
                             Con (SOME (Short «::»))
                               [Lit (Word8 119w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 159w);
                                   Con (SOME (Short «::»)) [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]]]]])))) -/
def arm8_enc_arith_suboverflow_v : v :=
  Closure (merge_env arm8Prog_env_39 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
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
                        [Lit (Word8 (n2w 235)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v4")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 248))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 224))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 119)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 159)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 154)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))))

/- HOL4: arm8Prog_env_40 = write «arm8_enc_arith_suboverflow» arm8_enc_arith_suboverflow_v arm8Prog_env_39 -/
def arm8Prog_env_40 : sem_env v :=
  write (implode (lit "arm8_enc_arith_suboverflow")) arm8_enc_arith_suboverflow_v arm8Prog_env_39

/- HOL4: arm8_enc_arith_addoverflow_v =
  Closure (merge_env arm8Prog_env_40 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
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
                          Lit (Word8 3w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 171w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                      Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 224w)];
                             Con (SOME (Short «::»))
                               [Lit (Word8 119w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 159w);
                                   Con (SOME (Short «::»)) [Lit (Word8 154w); Con (SOME (Short «[]»)) []]]]]]]]])))) -/
def arm8_enc_arith_addoverflow_v : v :=
  Closure (merge_env arm8Prog_env_40 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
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
                        [Lit (Word8 (n2w 171)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v4")))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 248))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 224))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 119)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 159)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 154)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))))

/- HOL4: arm8Prog_env_41 = write «arm8_enc_arith_addoverflow» arm8_enc_arith_addoverflow_v arm8Prog_env_40 -/
def arm8Prog_env_41 : sem_env v :=
  write (implode (lit "arm8_enc_arith_addoverflow")) arm8_enc_arith_addoverflow_v arm8Prog_env_40

end arm8Prog
