import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg4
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

/- HOL4: <pretty text omitted: 107657 term nodes> -/
def mips_enc_arith_lsl_reg_v : v :=
  Closure (merge_env mipsProg_env_43 (merge_env riscvProg_env_56 init_env)) (implode (lit "v301"))
    (Fun (implode (lit "v302"))
      (Fun (implode (lit "v303"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
              [App (FromTo IntT (WordT W8))
                  [App (FromTo (WordT W64) IntT)
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Mat
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "mips_shv"))),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsl")))))
                                                    []],
                                              Con none
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v303")))],
                                                      Lit (Word8 (n2w 3))],
                                                  Con none
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v302")))],
                                                          Lit (Word8 (n2w 3))],
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v301")))],
                                                          Lit (Word8 (n2w 3))]]]])
                                          [(Pcon (some («namespace».Short (implode (lit "Dsll"))))
                                                [Pvar (implode (lit "v5"))],
                                              Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v1"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 6))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v4"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 240518168576))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Dsll32"))))
                                                [Pvar (implode (lit "v10"))],
                                              Mat (Ident («namespace».Short (implode (lit "v10"))))
                                                [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v8"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v6"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 6))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v7"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v9"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 257698037760))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Dsllv"))))
                                                [Pvar (implode (lit "v15"))],
                                              Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v11"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 11))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v14"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 21))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v12"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 85899345920))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Dsra"))))
                                                [Pvar (implode (lit "v20"))],
                                              Mat (Ident («namespace».Short (implode (lit "v20"))))
                                                [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v18"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v16"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 6))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v17"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v19"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 253403070464))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Dsra32"))))
                                                [Pvar (implode (lit "v25"))],
                                              Mat (Ident («namespace».Short (implode (lit "v25"))))
                                                [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v23"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v21"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 6))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v22"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v24"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 270582939648))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Dsrav"))))
                                                [Pvar (implode (lit "v30"))],
                                              Mat (Ident («namespace».Short (implode (lit "v30"))))
                                                [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v26"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 11))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v29"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 21))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v27"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 98784247808))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Dsrl"))))
                                                [Pvar (implode (lit "v35"))],
                                              Mat (Ident («namespace».Short (implode (lit "v35"))))
                                                [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v33"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v31"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 6))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v32"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v34"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 249108103168))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Dsrl32"))))
                                                [Pvar (implode (lit "v40"))],
                                              Mat (Ident («namespace».Short (implode (lit "v40"))))
                                                [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v38"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v36"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 6))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v37"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v39"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 266287972352))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Dsrlv"))))
                                                [Pvar (implode (lit "v45"))],
                                              Mat (Ident («namespace».Short (implode (lit "v45"))))
                                                [(Pcon none [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v43"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v41"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 11))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v44"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 21))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v42"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 94489280512))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Sll"))))
                                                [Pvar (implode (lit "v50"))],
                                              Mat (Ident («namespace».Short (implode (lit "v50"))))
                                                [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v46"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 6))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v47"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v49"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 16))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Sllv"))))
                                                [Pvar (implode (lit "v55"))],
                                              Mat (Ident («namespace».Short (implode (lit "v55"))))
                                                [(Pcon none [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v53"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v51"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 11))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v54"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 21))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v52"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 17179869184))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Sra"))))
                                                [Pvar (implode (lit "v60"))],
                                              Mat (Ident («namespace».Short (implode (lit "v60"))))
                                                [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v58"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v56"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 6))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v57"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v59"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 12884901888))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Srav"))))
                                                [Pvar (implode (lit "v65"))],
                                              Mat (Ident («namespace».Short (implode (lit "v65"))))
                                                [(Pcon none [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v63"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v61"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 11))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v64"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 21))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v62"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 30064771072))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Srl"))))
                                                [Pvar (implode (lit "v70"))],
                                              Mat (Ident («namespace».Short (implode (lit "v70"))))
                                                [(Pcon none [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v68"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v66"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 6))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v67"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v69"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 8589934592))]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Srlv"))))
                                                [Pvar (implode (lit "v75"))],
                                              Mat (Ident («namespace».Short (implode (lit "v75"))))
                                                [(Pcon none [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v73"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                                          App (ast.Arith ast.Or (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                                [App (ast.Arith ast.And (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v71"))),
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 248))]]],
                                                                          Lit (Word64 (n2w 3))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 11))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v74"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 21))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v72"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 25769803776))]]])])])],
                                        Lit (Word64 (n2w 56))],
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
                                          [Mat
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "mips_shv"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Lsl")))))
                                                        []],
                                                  Con none
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v303")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Con none
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v302")))],
                                                              Lit (Word8 (n2w 3))],
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v301")))],
                                                              Lit (Word8 (n2w 3))]]]])
                                              [(Pcon (some («namespace».Short (implode (lit "Dsll"))))
                                                    [Pvar (implode (lit "v80"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v80"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v78"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v77")),
                                                                  Pvar (implode (lit "v76"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v76"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 6))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v77"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v79"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 240518168576))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Dsll32"))))
                                                    [Pvar (implode (lit "v85"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v85"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v83"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v82")),
                                                                  Pvar (implode (lit "v81"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v81"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 6))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v82"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v84"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 257698037760))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Dsllv"))))
                                                    [Pvar (implode (lit "v90"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v90"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v88"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v87")),
                                                                  Pvar (implode (lit "v86"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v86"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v89"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 21))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v87"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 85899345920))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Dsra"))))
                                                    [Pvar (implode (lit "v95"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v95"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v93"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v92")),
                                                                  Pvar (implode (lit "v91"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v91"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 6))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v92"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v94"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 253403070464))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Dsra32"))))
                                                    [Pvar (implode (lit "v100"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v100"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v98"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v97")),
                                                                  Pvar (implode (lit "v96"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v96"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 6))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v97"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v99"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 270582939648))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Dsrav"))))
                                                    [Pvar (implode (lit "v105"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v105"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v104")), Pvar (implode (lit "v103"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v103"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v102")),
                                                                  Pvar (implode (lit "v101"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v101"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v104"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 21))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v102"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 98784247808))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Dsrl"))))
                                                    [Pvar (implode (lit "v110"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v110"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v109")), Pvar (implode (lit "v108"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v108"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v107")),
                                                                  Pvar (implode (lit "v106"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v106"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 6))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v107"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v109"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 249108103168))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Dsrl32"))))
                                                    [Pvar (implode (lit "v115"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v115"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v113"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v112")),
                                                                  Pvar (implode (lit "v111"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v111"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 6))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v112"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v114"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 266287972352))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Dsrlv"))))
                                                    [Pvar (implode (lit "v120"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v120"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v119")), Pvar (implode (lit "v118"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v118"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v117")),
                                                                  Pvar (implode (lit "v116"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v116"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v119"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 21))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v117"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 94489280512))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Sll"))))
                                                    [Pvar (implode (lit "v125"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v125"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v124")), Pvar (implode (lit "v123"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v123"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v122")),
                                                                  Pvar (implode (lit "v121"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v121"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 6))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v122"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v124"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Sllv"))))
                                                    [Pvar (implode (lit "v130"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v130"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v129")), Pvar (implode (lit "v128"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v128"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v127")),
                                                                  Pvar (implode (lit "v126"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v126"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v129"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 21))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v127"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 17179869184))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Sra"))))
                                                    [Pvar (implode (lit "v135"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v135"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v134")), Pvar (implode (lit "v133"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v133"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v132")),
                                                                  Pvar (implode (lit "v131"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v131"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 6))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v132"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v134"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 12884901888))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Srav"))))
                                                    [Pvar (implode (lit "v140"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v140"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v139")), Pvar (implode (lit "v138"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v138"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v137")),
                                                                  Pvar (implode (lit "v136"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v136"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v139"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 21))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v137"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 30064771072))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Srl"))))
                                                    [Pvar (implode (lit "v145"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v145"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v144")), Pvar (implode (lit "v143"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v143"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v142")),
                                                                  Pvar (implode (lit "v141"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v141"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 6))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v142"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v144"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 8589934592))]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Srlv"))))
                                                    [Pvar (implode (lit "v150"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v150"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v149")), Pvar (implode (lit "v148"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v148"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v147")),
                                                                  Pvar (implode (lit "v146"))],
                                                              App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v146"))),
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 248))]]],
                                                                              Lit (Word64 (n2w 3))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 11))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v149"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 21))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v147"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 25769803776))]]])])])],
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
                                              [Mat
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "mips_shv"))),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Lsl")))))
                                                            []],
                                                      Con none
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v303")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Con none
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v302")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v301")))],
                                                                  Lit (Word8 (n2w 3))]]]])
                                                  [(Pcon (some («namespace».Short (implode (lit "Dsll"))))
                                                        [Pvar (implode (lit "v155"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v155"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v154")),
                                                                Pvar (implode (lit "v153"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v153"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v152")),
                                                                      Pvar (implode (lit "v151"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v151"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 6))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v152"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v154"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 240518168576))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Dsll32"))))
                                                        [Pvar (implode (lit "v160"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v160"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v159")),
                                                                Pvar (implode (lit "v158"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v158"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v157")),
                                                                      Pvar (implode (lit "v156"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v156"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 6))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v157"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v159"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 257698037760))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Dsllv"))))
                                                        [Pvar (implode (lit "v165"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v165"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v164")),
                                                                Pvar (implode (lit "v163"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v163"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v162")),
                                                                      Pvar (implode (lit "v161"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v161"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v164"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 21))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v162"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 85899345920))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Dsra"))))
                                                        [Pvar (implode (lit "v170"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v170"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v169")),
                                                                Pvar (implode (lit "v168"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v168"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v167")),
                                                                      Pvar (implode (lit "v166"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v166"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 6))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v167"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v169"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 253403070464))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Dsra32"))))
                                                        [Pvar (implode (lit "v175"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v175"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v174")),
                                                                Pvar (implode (lit "v173"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v173"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v172")),
                                                                      Pvar (implode (lit "v171"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v171"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 6))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v172"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v174"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 270582939648))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Dsrav"))))
                                                        [Pvar (implode (lit "v180"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v180"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v179")),
                                                                Pvar (implode (lit "v178"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v178"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v177")),
                                                                      Pvar (implode (lit "v176"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v176"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v179"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 21))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v177"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 98784247808))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Dsrl"))))
                                                        [Pvar (implode (lit "v185"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v185"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v184")),
                                                                Pvar (implode (lit "v183"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v183"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v182")),
                                                                      Pvar (implode (lit "v181"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v181"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 6))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v182"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v184"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 249108103168))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Dsrl32"))))
                                                        [Pvar (implode (lit "v190"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v190"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v189")),
                                                                Pvar (implode (lit "v188"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v188"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v187")),
                                                                      Pvar (implode (lit "v186"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v186"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 6))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v187"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v189"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 266287972352))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Dsrlv"))))
                                                        [Pvar (implode (lit "v195"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v195"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v194")),
                                                                Pvar (implode (lit "v193"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v193"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v192")),
                                                                      Pvar (implode (lit "v191"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v191"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v194"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 21))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v192"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 94489280512))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Sll"))))
                                                        [Pvar (implode (lit "v200"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v200"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v199")),
                                                                Pvar (implode (lit "v198"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v198"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v197")),
                                                                      Pvar (implode (lit "v196"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v196"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 6))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v197"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [App (FromTo (WordT W8) IntT)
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
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v199"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Sllv"))))
                                                        [Pvar (implode (lit "v205"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v205"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v204")),
                                                                Pvar (implode (lit "v203"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v203"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v202")),
                                                                      Pvar (implode (lit "v201"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v201"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v204"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 21))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v202"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 17179869184))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Sra"))))
                                                        [Pvar (implode (lit "v210"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v210"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v209")),
                                                                Pvar (implode (lit "v208"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v208"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v207")),
                                                                      Pvar (implode (lit "v206"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v206"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 6))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v207"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v209"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 12884901888))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Srav"))))
                                                        [Pvar (implode (lit "v215"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v215"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v214")),
                                                                Pvar (implode (lit "v213"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v213"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v212")),
                                                                      Pvar (implode (lit "v211"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v211"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v214"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 21))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v212"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 30064771072))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Srl"))))
                                                        [Pvar (implode (lit "v220"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v220"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v219")),
                                                                Pvar (implode (lit "v218"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v218"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v217")),
                                                                      Pvar (implode (lit "v216"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v216"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 6))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v217"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v219"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 8589934592))]]])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "Srlv"))))
                                                        [Pvar (implode (lit "v225"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v225"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v224")),
                                                                Pvar (implode (lit "v223"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v223"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v222")),
                                                                      Pvar (implode (lit "v221"))],
                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [App (FromTo (WordT W8) IntT)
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
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v221"))),
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))]]],
                                                                                  Lit (Word64 (n2w 3))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 11))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v224"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 21))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v222"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 25769803776))]]])])])],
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
                                                  [Mat
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "mips_shv"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Lsl")))))
                                                                []],
                                                          Con none
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v303")))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Con none
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v302")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v301")))],
                                                                      Lit (Word8 (n2w 3))]]]])
                                                      [(Pcon (some («namespace».Short (implode (lit "Dsll"))))
                                                            [Pvar (implode (lit "v230"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v230"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v229")),
                                                                    Pvar (implode (lit "v228"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v228"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v227")),
                                                                          Pvar (implode (lit "v226"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v226"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 6))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v227"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 11))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v229"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 240518168576))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Dsll32"))))
                                                            [Pvar (implode (lit "v235"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v235"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v234")),
                                                                    Pvar (implode (lit "v233"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v233"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v232")),
                                                                          Pvar (implode (lit "v231"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v231"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 6))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v232"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 11))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v234"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 257698037760))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Dsllv"))))
                                                            [Pvar (implode (lit "v240"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v240"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v239")),
                                                                    Pvar (implode (lit "v238"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v238"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v237")),
                                                                          Pvar (implode (lit "v236"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v236"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v239"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 21))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v237"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 85899345920))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Dsra"))))
                                                            [Pvar (implode (lit "v245"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v245"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v244")),
                                                                    Pvar (implode (lit "v243"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v243"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v242")),
                                                                          Pvar (implode (lit "v241"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v241"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 6))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v242"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 11))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v244"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 253403070464))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Dsra32"))))
                                                            [Pvar (implode (lit "v250"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v250"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v249")),
                                                                    Pvar (implode (lit "v248"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v248"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v247")),
                                                                          Pvar (implode (lit "v246"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v246"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 6))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v247"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 11))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v249"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 270582939648))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Dsrav"))))
                                                            [Pvar (implode (lit "v255"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v255"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v254")),
                                                                    Pvar (implode (lit "v253"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v253"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v252")),
                                                                          Pvar (implode (lit "v251"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v251"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v254"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 21))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v252"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 98784247808))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Dsrl"))))
                                                            [Pvar (implode (lit "v260"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v260"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v259")),
                                                                    Pvar (implode (lit "v258"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v258"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v257")),
                                                                          Pvar (implode (lit "v256"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v256"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 6))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v257"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 11))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v259"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 249108103168))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Dsrl32"))))
                                                            [Pvar (implode (lit "v265"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v265"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v264")),
                                                                    Pvar (implode (lit "v263"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v263"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v262")),
                                                                          Pvar (implode (lit "v261"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v261"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 6))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v262"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 11))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v264"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 266287972352))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Dsrlv"))))
                                                            [Pvar (implode (lit "v270"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v270"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v269")),
                                                                    Pvar (implode (lit "v268"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v268"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v267")),
                                                                          Pvar (implode (lit "v266"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v266"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v269"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 21))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v267"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 94489280512))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Sll"))))
                                                            [Pvar (implode (lit "v275"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v275"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v274")),
                                                                    Pvar (implode (lit "v273"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v273"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v272")),
                                                                          Pvar (implode (lit "v271"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v271"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 6))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v272"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 11))],
                                                                              App
                                                                                (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v274"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Sllv"))))
                                                            [Pvar (implode (lit "v280"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v280"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v279")),
                                                                    Pvar (implode (lit "v278"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v278"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v277")),
                                                                          Pvar (implode (lit "v276"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v276"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v279"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 21))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v277"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 17179869184))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Sra"))))
                                                            [Pvar (implode (lit "v285"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v285"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v284")),
                                                                    Pvar (implode (lit "v283"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v283"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v282")),
                                                                          Pvar (implode (lit "v281"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v281"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 6))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v282"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 11))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v284"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 12884901888))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Srav"))))
                                                            [Pvar (implode (lit "v290"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v290"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v289")),
                                                                    Pvar (implode (lit "v288"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v288"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v287")),
                                                                          Pvar (implode (lit "v286"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v286"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v289"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 21))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v287"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 30064771072))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Srl"))))
                                                            [Pvar (implode (lit "v295"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v295"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v294")),
                                                                    Pvar (implode (lit "v293"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v293"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v292")),
                                                                          Pvar (implode (lit "v291"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v291"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 6))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v292"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 11))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v294"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit (Word64 (n2w 8589934592))]]])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Srlv"))))
                                                            [Pvar (implode (lit "v300"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v300"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v299")),
                                                                    Pvar (implode (lit "v298"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v298"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v297")),
                                                                          Pvar (implode (lit "v296"))],
                                                                      App (ast.Arith ast.Or (WordT W64))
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
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsr)
                                                                                                          (WordT W8))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v296"))),
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit
                                                                                                    (Word8
                                                                                                      (n2w 248))]]],
                                                                                      Lit (Word64 (n2w 3))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 11))],
                                                                          App (ast.Arith ast.Or (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v299"))),
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    3))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 248))]]],
                                                                                          Lit (Word64 (n2w 3))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 21))],
                                                                              App (ast.Arith ast.Or (WordT W64))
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
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v297"))),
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
                                                                                                                248))]]],
                                                                                              Lit (Word64 (n2w 3))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 16))],
                                                                                  Lit
                                                                                    (Word64 (n2w 25769803776))]]])])])],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 1095216660480))],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: mipsProg_env_44 = write «mips_enc_arith_lsl_reg» mips_enc_arith_lsl_reg_v mipsProg_env_43 -/
def mipsProg_env_44 : sem_env v :=
  write (implode (lit "mips_enc_arith_lsl_reg")) mips_enc_arith_lsl_reg_v mipsProg_env_43

/- HOL4: mips_enc_arith_add_imm_v =
  Closure (merge_env mipsProg_env_44 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 100w)];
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
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def mips_enc_arith_add_imm_v : v :=
  Closure (merge_env mipsProg_env_44 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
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
                Lit (Word8 (n2w 100))],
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
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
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
                                            Lit (Word64 (n2w 8))],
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
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: mipsProg_env_45 = write «mips_enc_arith_add_imm» mips_enc_arith_add_imm_v mipsProg_env_44 -/
def mipsProg_env_45 : sem_env v :=
  write (implode (lit "mips_enc_arith_add_imm")) mips_enc_arith_add_imm_v mipsProg_env_44

/- HOL4: mips_enc_arith_sub_imm_v =
  Closure (merge_env mipsProg_env_45 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 100w)];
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
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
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
                                                 [Lit (IntLit 65535);
                                                  App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                 Lit (Word64 0w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 48w)]]]]; Lit (Word64 48w)];
                                         Lit (Word64 56w)]; Lit (Word64 48w)]; Lit (Word64 0xFF000000000000w)];
                                Lit (Word64 48w)]]]; Lit (Word8 0w)];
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
                                                    [Lit (IntLit 65535);
                                                     App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                    Lit (Word64 0w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 48w)]]]]; Lit (Word64 48w)];
                                            Lit (Word64 48w)]; Lit (Word64 48w)]; Lit (Word64 0xFF000000000000w)];
                                   Lit (Word64 48w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]))) -/
def mips_enc_arith_sub_imm_v : v :=
  Closure (merge_env mipsProg_env_45 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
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
                Lit (Word8 (n2w 100))],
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
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
                        Lit (Word8 (n2w 3))]],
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
                                                          [Lit (IntLit (int_of_num 65535)),
                                                            App (FromTo (WordT W64) IntT)
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (ast.Arith ast.And (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word64 (n2w 0))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 48))]]]],
                                                    Lit (Word64 (n2w 48))],
                                                Lit (Word64 (n2w 56))],
                                            Lit (Word64 (n2w 48))],
                                        Lit (Word64 (n2w 71776119061217280))],
                                    Lit (Word64 (n2w 48))]]],
                        Lit (Word8 (n2w 0))],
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
                                                              [Lit (IntLit (int_of_num 65535)),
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
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 48))]]]],
                                                        Lit (Word64 (n2w 48))],
                                                    Lit (Word64 (n2w 48))],
                                                Lit (Word64 (n2w 48))],
                                            Lit (Word64 (n2w 71776119061217280))],
                                        Lit (Word64 (n2w 48))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: mipsProg_env_46 = write «mips_enc_arith_sub_imm» mips_enc_arith_sub_imm_v mipsProg_env_45 -/
def mipsProg_env_46 : sem_env v :=
  write (implode (lit "mips_enc_arith_sub_imm")) mips_enc_arith_sub_imm_v mipsProg_env_45

/- HOL4: mips_enc_arith_and_imm_v =
  Closure (merge_env mipsProg_env_46 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 48w)];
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
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def mips_enc_arith_and_imm_v : v :=
  Closure (merge_env mipsProg_env_46 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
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
                Lit (Word8 (n2w 48))],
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
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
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
                                            Lit (Word64 (n2w 8))],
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
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: mipsProg_env_47 = write «mips_enc_arith_and_imm» mips_enc_arith_and_imm_v mipsProg_env_46 -/
def mipsProg_env_47 : sem_env v :=
  write (implode (lit "mips_enc_arith_and_imm")) mips_enc_arith_and_imm_v mipsProg_env_46

/- HOL4: mips_enc_arith_or_imm_v =
  Closure (merge_env mipsProg_env_47 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 52w)];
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
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def mips_enc_arith_or_imm_v : v :=
  Closure (merge_env mipsProg_env_47 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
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
                Lit (Word8 (n2w 52))],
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
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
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
                                            Lit (Word64 (n2w 8))],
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
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: mipsProg_env_48 = write «mips_enc_arith_or_imm» mips_enc_arith_or_imm_v mipsProg_env_47 -/
def mipsProg_env_48 : sem_env v :=
  write (implode (lit "mips_enc_arith_or_imm")) mips_enc_arith_or_imm_v mipsProg_env_47

end mipsProg
