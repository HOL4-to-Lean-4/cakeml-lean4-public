import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog1
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64Prog
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (AddCarry AddOverflow Addr Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Skip Store Store16 Store32 Store8 SubOverflow Xor addr asm asm_config binop cmp fp inst memop reg_imm)
open ast (Andalso App Asr BoolT Compare Con Equality FromTo Fun Geq Ident If IntLit IntT Leq Let ListAppend Lit Log Lsl Lsr Lt Mat Opapp Orelse Pcon Pvar Ror RoundDown StrLit W64 W8 Word64 Word8 WordT div_round exp lop op opb pat prim_type shift test word_size)
open mipsProg (mipsProg_env_70)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE WORD build_state no_change_refs)
open mlstring (implode mlstring)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open semanticPrimitives (Closure Conv ExnStamp Litv Refv TypeStamp W8array sem_env stamp state store_v v)
open x64_target (x64_config x64_enc)

/- HOL4: x64_enc_mem_load32_v =
  Closure (merge_env x64Prog_env_27 (merge_env mipsProg_env_70 init_env)) «v10»
    (Fun «v11»
       (Fun «v12»
          (Let (SOME «v9»)
             (App (Arith And (WordT W8))
                [Lit (Word8 112w);
                 App (Arith (Shift Lsl) (WordT W8))
                   [App (FromTo IntT (WordT W8))
                      [If (App (Test (Compare Lt) IntT) [Var (Short «v11»); Lit (IntLit 16)]) (Var (Short «v11»))
                         (Lit (IntLit 0))]; Lit (Word8 4w)]])
             (Let (SOME «v8») (App (FromTo IntT (WordT W64)) [Var (Short «v12»)])
                (Mat
                   (Mat
                      (Mat
                         (If
                            (Log Andalso (App (Test Equal (WordT W64)) [Var (Short «v8»); Lit (Word64 0w)])
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8)) [Var (Short «v9»); Lit (Word8 1w)];
                                      Lit (Word8 160w)]])) (Con NONE [Lit (IntLit 0); Con (SOME (Short «[]»)) []])
                            (If
                               (Log Andalso
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                      Var (Short «v8»)])
                                  (App Opapp
                                     [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v8»)];
                                      Lit (Word64 127w)]))
                               (Con NONE
                                  [Lit (IntLit 1);
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v8»)];
                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]])
                               (If
                                  (Log Andalso
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                         Var (Short «v8»)])
                                     (App Opapp
                                        [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v8»)];
                                         Lit (Word64 0x7FFFFFFFw)]))
                                  (Con NONE
                                     [Lit (IntLit 4);
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v8»)];
                                                     Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 255w);
                                                           App (Arith (Shift Lsr) (WordT W64))
                                                             [Var (Short «v8»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)];
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [Lit (Word64 255w);
                                                              App (Arith (Shift Lsr) (WordT W64))
                                                                [Var (Short «v8»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                                  Lit (Word8 0w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 255w);
                                                                 App (Arith (Shift Lsr) (WordT W64))
                                                                   [Var (Short «v8»); Lit (Word64 24w)]];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]])
                                  (Con NONE [Lit (IntLit 8); Con (SOME (Short «[]»)) []]))))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           If
                             (Log Orelse (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
                                (Log Orelse (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
                                   (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])))
                             (Con (SOME (Short «Some»))
                                [Con NONE
                                   [App (Arith Or (WordT W8))
                                      [App (Arith And (WordT W8))
                                         [Lit (Word8 64w);
                                          App (Arith (Shift Lsl) (WordT W8))
                                            [App (Arith (Shift Lsl) (WordT W8))
                                               [App (Arith (Shift Lsr) (WordT W8))
                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                     [App (FromTo IntT (WordT W8))
                                                        [If
                                                           (App (Test (Compare Lt) IntT)
                                                              [Var (Short «v10»); Lit (IntLit 16)]) (Var (Short «v10»))
                                                           (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                                Lit (Word8 4w)]; Lit (Word8 2w)]];
                                       App (Arith And (WordT W8))
                                         [Lit (Word8 16w);
                                          App (Arith (Shift Lsl) (WordT W8))
                                            [App (Arith (Shift Lsr) (WordT W8))
                                               [App (Arith (Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                     [If
                                                        (App (Test (Compare Lt) IntT)
                                                           [Var (Short «v11»); Lit (IntLit 16)]) (Var (Short «v11»))
                                                        (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                             Lit (Word8 4w)]]];
                                    Con (SOME (Short «::»))
                                      [App (Arith Or (WordT W8))
                                         [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v9»); Lit (Word8 4w)];
                                          App (Arith Or (WordT W8))
                                            [App (Arith (Shift Lsl) (WordT W8))
                                               [App (Arith (Shift Lsr) (WordT W8))
                                                  [App (Arith And (WordT W8))
                                                     [Lit (Word8 112w);
                                                      App (Arith (Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                           [If
                                                              (App (Test (Compare Lt) IntT)
                                                                 [Var (Short «v10»); Lit (IntLit 16)])
                                                              (Var (Short «v10»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                                   Lit (Word8 4w)]; Lit (Word8 3w)];
                                             App (Arith (Shift Lsl) (WordT W8))
                                               [If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
                                                  (Lit (Word8 0w))
                                                  (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
                                                     (Lit (Word8 1w)) (Lit (Word8 2w))); Lit (Word8 6w)]]];
                                       App ListAppend
                                         [If
                                            (App (Test Equal (WordT W8))
                                               [App (Arith (Shift Lsl) (WordT W8)) [Var (Short «v9»); Lit (Word8 1w)];
                                                Lit (Word8 128w)])
                                            (Con (SOME (Short «::»)) [Lit (Word8 36w); Con (SOME (Short «[]»)) []])
                                            (Con (SOME (Short «[]»)) []); Var (Short «v1»)]]]])
                             (Con (SOME (Short «None»)) []))])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                        Mat (Var (Short «v5»))
                          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                            App ListAppend
                              [App ListAppend
                                 [If
                                    (App (Test Equal (WordT W8))
                                       [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v4»)]; Lit (Word8 0w)])
                                    (Con (SOME (Short «[]»)) [])
                                    (Con (SOME (Short «::»))
                                       [App (Arith Or (WordT W8))
                                          [App (Arith And (WordT W8))
                                             [Lit (Word8 7w);
                                              App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v4»); Lit (Word8 4w)]];
                                           Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]);
                                  Con (SOME (Short «::»)) [Lit (Word8 139w); Con (SOME (Short «[]»)) []]];
                               Var (Short «v3»)])])])
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                     Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v6»)])]))))) -/
def x64_enc_mem_load32_v : v :=
  Closure (merge_env x64Prog_env_27 (merge_env mipsProg_env_70 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v12"))
        (Let (some (implode (lit "v9")))
          (App (ast.Arith ast.And (WordT W8))
            [Lit (Word8 (n2w 112)),
              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [If
                        (App (ast.Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 16))])
                        (Ident («namespace».Short (implode (lit "v11")))) (Lit (IntLit (int_of_num 0)))],
                  Lit (Word8 (n2w 4))]])
          (Let (some (implode (lit "v8")))
            (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v12")))])
            (Mat
              (Mat
                (Mat
                  (If
                    (Log Andalso
                      (App (ast.Test ast.Equal (WordT W64))
                        [Ident («namespace».Short (implode (lit "v8"))), Lit (Word64 (n2w 0))])
                      (App (ast.Arith ast.Not BoolT)
                        [App (ast.Test ast.Equal (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [Ident («namespace».Short (implode (lit "v9"))), Lit (Word8 (n2w 1))],
                              Lit (Word8 (n2w 160))]]))
                    (Con none [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) []])
                    (If
                      (Log Andalso
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "arm8Prog"))
                                    («namespace».Short (implode (lit "word_le_1")))),
                                Lit (Word64 (n2w 18446744073709551488))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "arm8Prog"))
                                    («namespace».Short (implode (lit "word_le_1")))),
                                Ident («namespace».Short (implode (lit "v8")))],
                            Lit (Word64 (n2w 127))]))
                      (Con none
                        [Lit (IntLit (int_of_num 1)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 255)),
                                                  Ident («namespace».Short (implode (lit "v8")))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (If
                        (Log Andalso
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "arm8Prog"))
                                      («namespace».Short (implode (lit "word_le_1")))),
                                  Lit (Word64 (n2w 18446744071562067968))],
                              Ident («namespace».Short (implode (lit "v8")))])
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "arm8Prog"))
                                      («namespace».Short (implode (lit "word_le_1")))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Lit (Word64 (n2w 2147483647))]))
                        (Con none
                          [Lit (IntLit (int_of_num 4)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 255)),
                                                    Ident («namespace».Short (implode (lit "v8")))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 255)),
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v8"))),
                                                            Lit (Word64 (n2w 8))]],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 255)),
                                                            App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                                Lit (Word64 (n2w 16))]],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 255)),
                                                                App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v8"))),
                                                                    Lit (Word64 (n2w 24))]],
                                                            Lit (Word64 (n2w 0))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                        (Con none
                          [Lit (IntLit (int_of_num 8)), Con (some («namespace».Short (implode (lit "[]")))) []]))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      If
                        (Log Orelse
                          (App (ast.Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
                          (Log Orelse
                            (App (ast.Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                            (App (ast.Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])))
                        (Con (some («namespace».Short (implode (lit "Some"))))
                          [Con none
                              [App (ast.Arith ast.Or (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [Lit (Word8 (n2w 64)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v10"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 7))],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 2))]],
                                    App (ast.Arith ast.And (WordT W8))
                                      [Lit (Word8 (n2w 16)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [If
                                                          (App (ast.Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "v11"))),
                                                              Lit (IntLit (int_of_num 16))])
                                                          (Ident («namespace».Short (implode (lit "v11"))))
                                                          (Lit (IntLit (int_of_num 0)))],
                                                    Lit (Word8 (n2w 4))],
                                                Lit (Word8 (n2w 7))],
                                            Lit (Word8 (n2w 4))]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith ast.Or (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [Ident («namespace».Short (implode (lit "v9"))), Lit (Word8 (n2w 4))],
                                        App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [Lit (Word8 (n2w 112)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [If
                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                    [Ident («namespace».Short (implode (lit "v10"))),
                                                                      Lit (IntLit (int_of_num 16))])
                                                                  (Ident («namespace».Short (implode (lit "v10"))))
                                                                  (Lit (IntLit (int_of_num 0)))],
                                                            Lit (Word8 (n2w 4))]],
                                                    Lit (Word8 (n2w 4))],
                                                Lit (Word8 (n2w 3))],
                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [If
                                                  (App (ast.Test ast.Equal IntT)
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (IntLit (int_of_num 0))])
                                                  (Lit (Word8 (n2w 0)))
                                                  (If
                                                    (App (ast.Test ast.Equal IntT)
                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                        Lit (IntLit (int_of_num 1))])
                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 2)))),
                                                Lit (Word8 (n2w 6))]]],
                                    App ListAppend
                                      [If
                                          (App (ast.Test ast.Equal (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v9"))), Lit (Word8 (n2w 1))],
                                              Lit (Word8 (n2w 128))])
                                          (Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 36)),
                                              Con (some («namespace».Short (implode (lit "[]")))) []])
                                          (Con (some («namespace».Short (implode (lit "[]")))) []),
                                        Ident («namespace».Short (implode (lit "v1")))]]]])
                        (Con (some («namespace».Short (implode (lit "None")))) []))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          App ListAppend
                            [App ListAppend
                                [If
                                    (App (ast.Test ast.Equal (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v4")))],
                                        Lit (Word8 (n2w 0))])
                                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [Lit (Word8 (n2w 7)),
                                                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                    Lit (Word8 (n2w 4))]],
                                            Lit (Word8 (n2w 64))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 139)), Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v3")))])])])
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v7"))),
                      Ident («namespace».Short (implode (lit "v6")))])])))))

/- HOL4: x64Prog_env_28 = write «x64_enc_mem_load32» x64_enc_mem_load32_v x64Prog_env_27 -/
def x64Prog_env_28 : sem_env v :=
  write (implode (lit "x64_enc_mem_load32")) x64_enc_mem_load32_v x64Prog_env_27

/- HOL4: x64_enc_arith_suboverflow_v =
  Closure (merge_env x64Prog_env_28 (merge_env mipsProg_env_70 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v1»)
             (App (Arith And (WordT W8))
                [Lit (Word8 16w);
                 App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Lit (IntLit 16)]) (Var (Short «v4»))
                               (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]])
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith Or (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 64w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                              (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                   Lit (Word8 4w)]; Lit (Word8 2w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                           (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                 Con (SOME (Short «::»))
                   [Lit (Word8 41w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 112w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 112w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                              (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 192w)]];
                       App ListAppend
                         [App ListAppend
                            [App ListAppend
                               [If
                                  (App (Test Equal (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 112w);
                                         If (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 16w)])
                                           (Lit (Word8 16w)) (Lit (Word8 0w))]; Lit (Word8 0w)])
                                  (Con (SOME (Short «[]»)) [])
                                  (Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 7w);
                                            If (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 16w)])
                                              (Lit (Word8 1w)) (Lit (Word8 0w))]; Lit (Word8 64w)];
                                      Con (SOME (Short «[]»)) []]);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 112w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Lit (IntLit 16)])
                                                    (Var (Short «v4»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                         Lit (Word8 4w)]; Lit (Word8 184w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]];
                             If
                               (App Equality
                                  [If (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 0w)])
                                     (Con (SOME (Short «[]»)) [])
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v1»); Lit (Word8 4w)];
                                            Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]); Con (SOME (Short «[]»)) []])
                               (Con (SOME (Short «::»)) [Lit (Word8 64w); Con (SOME (Short «[]»)) []])
                               (If (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 0w)])
                                  (Con (SOME (Short «[]»)) [])
                                  (Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v1»); Lit (Word8 4w)];
                                         Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]))];
                          Con (SOME (Short «::»))
                            [Lit (Word8 15w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 144w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 112w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Lit (IntLit 16)])
                                                    (Var (Short «v4»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                         Lit (Word8 4w)]; Lit (Word8 192w)]; Con (SOME (Short «[]»)) []]]]]]]])))) -/
def x64_enc_arith_suboverflow_v : v :=
  Closure (merge_env x64Prog_env_28 (merge_env mipsProg_env_70 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v1")))
          (App (ast.Arith ast.And (WordT W8))
            [Lit (Word8 (n2w 16)),
              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [If
                                (App (ast.Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 16))])
                                (Ident («namespace».Short (implode (lit "v4")))) (Lit (IntLit (int_of_num 0)))],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 7))],
                  Lit (Word8 (n2w 4))]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 64)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [If
                                                    (App (ast.Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "v3"))),
                                                        Lit (IntLit (int_of_num 16))])
                                                    (Ident («namespace».Short (implode (lit "v3"))))
                                                    (Lit (IntLit (int_of_num 0)))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 7))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 2))]],
                          App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]]],
                      Lit (Word8 (n2w 4))],
                  Lit (Word8 (n2w 72))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 41)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 112)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [If
                                            (App (ast.Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Lit (IntLit (int_of_num 16))])
                                            (Ident («namespace».Short (implode (lit "v2"))))
                                            (Lit (IntLit (int_of_num 0)))],
                                      Lit (Word8 (n2w 4))]],
                              Lit (Word8 (n2w 4))],
                          App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [Lit (Word8 (n2w 112)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [If
                                                    (App (ast.Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "v3"))),
                                                        Lit (IntLit (int_of_num 16))])
                                                    (Ident («namespace».Short (implode (lit "v3"))))
                                                    (Lit (IntLit (int_of_num 0)))],
                                              Lit (Word8 (n2w 4))]],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 192))]],
                      App ListAppend
                        [App ListAppend
                            [App ListAppend
                                [If
                                    (App (ast.Test ast.Equal (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [Lit (Word8 (n2w 112)),
                                            If
                                              (App (ast.Test ast.Equal (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 16))])
                                              (Lit (Word8 (n2w 16))) (Lit (Word8 (n2w 0)))],
                                        Lit (Word8 (n2w 0))])
                                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [Lit (Word8 (n2w 7)),
                                                If
                                                  (App (ast.Test ast.Equal (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (Word8 (n2w 16))])
                                                  (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0)))],
                                            Lit (Word8 (n2w 64))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 112)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [If
                                                            (App (ast.Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                                Lit (IntLit (int_of_num 16))])
                                                            (Ident («namespace».Short (implode (lit "v4"))))
                                                            (Lit (IntLit (int_of_num 0)))],
                                                      Lit (Word8 (n2w 4))]],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 184))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 0)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 0)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 0)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                              If
                                (App Equality
                                  [If
                                      (App (ast.Test ast.Equal (WordT W8))
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 0))])
                                      (Con (some («namespace».Short (implode (lit "[]")))) [])
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 4))],
                                              Lit (Word8 (n2w 64))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                                    Con (some («namespace».Short (implode (lit "[]")))) []])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 64)), Con (some («namespace».Short (implode (lit "[]")))) []])
                                (If
                                  (App (ast.Test ast.Equal (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 0))])
                                  (Con (some («namespace».Short (implode (lit "[]")))) [])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 64))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 15)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 144)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 112)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [If
                                                            (App (ast.Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                                Lit (IntLit (int_of_num 16))])
                                                            (Ident («namespace».Short (implode (lit "v4"))))
                                                            (Lit (IntLit (int_of_num 0)))],
                                                      Lit (Word8 (n2w 4))]],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 192))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]))))

/- HOL4: x64Prog_env_29 = write «x64_enc_arith_suboverflow» x64_enc_arith_suboverflow_v x64Prog_env_28 -/
def x64Prog_env_29 : sem_env v :=
  write (implode (lit "x64_enc_arith_suboverflow")) x64_enc_arith_suboverflow_v x64Prog_env_28

/- HOL4: x64_enc_arith_addoverflow_v =
  Closure (merge_env x64Prog_env_29 (merge_env mipsProg_env_70 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v1»)
             (App (Arith And (WordT W8))
                [Lit (Word8 16w);
                 App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Lit (IntLit 16)]) (Var (Short «v4»))
                               (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]])
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith Or (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 64w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                              (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                   Lit (Word8 4w)]; Lit (Word8 2w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                           (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                 Con (SOME (Short «::»))
                   [Lit (Word8 1w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 112w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 112w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                              (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 192w)]];
                       App ListAppend
                         [App ListAppend
                            [App ListAppend
                               [If
                                  (App (Test Equal (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 112w);
                                         If (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 16w)])
                                           (Lit (Word8 16w)) (Lit (Word8 0w))]; Lit (Word8 0w)])
                                  (Con (SOME (Short «[]»)) [])
                                  (Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 7w);
                                            If (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 16w)])
                                              (Lit (Word8 1w)) (Lit (Word8 0w))]; Lit (Word8 64w)];
                                      Con (SOME (Short «[]»)) []]);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 112w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Lit (IntLit 16)])
                                                    (Var (Short «v4»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                         Lit (Word8 4w)]; Lit (Word8 184w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]];
                             If
                               (App Equality
                                  [If (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 0w)])
                                     (Con (SOME (Short «[]»)) [])
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v1»); Lit (Word8 4w)];
                                            Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]); Con (SOME (Short «[]»)) []])
                               (Con (SOME (Short «::»)) [Lit (Word8 64w); Con (SOME (Short «[]»)) []])
                               (If (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 0w)])
                                  (Con (SOME (Short «[]»)) [])
                                  (Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v1»); Lit (Word8 4w)];
                                         Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]))];
                          Con (SOME (Short «::»))
                            [Lit (Word8 15w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 144w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 112w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Lit (IntLit 16)])
                                                    (Var (Short «v4»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                         Lit (Word8 4w)]; Lit (Word8 192w)]; Con (SOME (Short «[]»)) []]]]]]]])))) -/
def x64_enc_arith_addoverflow_v : v :=
  Closure (merge_env x64Prog_env_29 (merge_env mipsProg_env_70 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v1")))
          (App (ast.Arith ast.And (WordT W8))
            [Lit (Word8 (n2w 16)),
              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [If
                                (App (ast.Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 16))])
                                (Ident («namespace».Short (implode (lit "v4")))) (Lit (IntLit (int_of_num 0)))],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 7))],
                  Lit (Word8 (n2w 4))]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 64)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [If
                                                    (App (ast.Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "v3"))),
                                                        Lit (IntLit (int_of_num 16))])
                                                    (Ident («namespace».Short (implode (lit "v3"))))
                                                    (Lit (IntLit (int_of_num 0)))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 7))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 2))]],
                          App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]]],
                      Lit (Word8 (n2w 4))],
                  Lit (Word8 (n2w 72))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 1)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 112)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [If
                                            (App (ast.Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Lit (IntLit (int_of_num 16))])
                                            (Ident («namespace».Short (implode (lit "v2"))))
                                            (Lit (IntLit (int_of_num 0)))],
                                      Lit (Word8 (n2w 4))]],
                              Lit (Word8 (n2w 4))],
                          App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [Lit (Word8 (n2w 112)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [If
                                                    (App (ast.Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "v3"))),
                                                        Lit (IntLit (int_of_num 16))])
                                                    (Ident («namespace».Short (implode (lit "v3"))))
                                                    (Lit (IntLit (int_of_num 0)))],
                                              Lit (Word8 (n2w 4))]],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 192))]],
                      App ListAppend
                        [App ListAppend
                            [App ListAppend
                                [If
                                    (App (ast.Test ast.Equal (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [Lit (Word8 (n2w 112)),
                                            If
                                              (App (ast.Test ast.Equal (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 16))])
                                              (Lit (Word8 (n2w 16))) (Lit (Word8 (n2w 0)))],
                                        Lit (Word8 (n2w 0))])
                                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [Lit (Word8 (n2w 7)),
                                                If
                                                  (App (ast.Test ast.Equal (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (Word8 (n2w 16))])
                                                  (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0)))],
                                            Lit (Word8 (n2w 64))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 112)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [If
                                                            (App (ast.Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                                Lit (IntLit (int_of_num 16))])
                                                            (Ident («namespace».Short (implode (lit "v4"))))
                                                            (Lit (IntLit (int_of_num 0)))],
                                                      Lit (Word8 (n2w 4))]],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 184))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 0)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 0)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 0)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                              If
                                (App Equality
                                  [If
                                      (App (ast.Test ast.Equal (WordT W8))
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 0))])
                                      (Con (some («namespace».Short (implode (lit "[]")))) [])
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 4))],
                                              Lit (Word8 (n2w 64))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                                    Con (some («namespace».Short (implode (lit "[]")))) []])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 64)), Con (some («namespace».Short (implode (lit "[]")))) []])
                                (If
                                  (App (ast.Test ast.Equal (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 0))])
                                  (Con (some («namespace».Short (implode (lit "[]")))) [])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 64))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 15)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 144)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 112)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [If
                                                            (App (ast.Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                                Lit (IntLit (int_of_num 16))])
                                                            (Ident («namespace».Short (implode (lit "v4"))))
                                                            (Lit (IntLit (int_of_num 0)))],
                                                      Lit (Word8 (n2w 4))]],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 192))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]))))

/- HOL4: x64Prog_env_30 = write «x64_enc_arith_addoverflow» x64_enc_arith_addoverflow_v x64Prog_env_29 -/
def x64Prog_env_30 : sem_env v :=
  write (implode (lit "x64_enc_arith_addoverflow")) x64_enc_arith_addoverflow_v x64Prog_env_29

/- HOL4: x64_enc_arith_addcarry_v =
  Closure (merge_env x64Prog_env_30 (merge_env mipsProg_env_70 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v1»)
             (App (Arith And (WordT W8))
                [Lit (Word8 16w);
                 App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Lit (IntLit 16)]) (Var (Short «v4»))
                               (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]])
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v1»); Lit (Word8 4w)]; Lit (Word8 72w)];
                 Con (SOME (Short «::»))
                   [Lit (Word8 131w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 112w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Lit (IntLit 16)])
                                        (Var (Short «v4»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                          Lit (Word8 248w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 1w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 245w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 64w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [If
                                                             (App (Test (Compare Lt) IntT)
                                                                [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                                                             (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                                  Lit (Word8 4w)]; Lit (Word8 2w)]];
                                         App (Arith And (WordT W8))
                                           [Lit (Word8 16w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «v2»); Lit (IntLit 16)]) (Var (Short «v2»))
                                                          (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                               Lit (Word8 4w)]]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 17w);
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 112w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [If
                                                       (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                                       (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                            Lit (Word8 4w)];
                                         App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 112w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [If
                                                             (App (Test (Compare Lt) IntT)
                                                                [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                                                             (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                                               Lit (Word8 3w)]; Lit (Word8 192w)]];
                                      App ListAppend
                                        [App ListAppend
                                           [App ListAppend
                                              [If
                                                 (App (Test Equal (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 112w);
                                                        If
                                                          (App (Test Equal (WordT W8))
                                                             [Var (Short «v1»); Lit (Word8 16w)]) (Lit (Word8 16w))
                                                          (Lit (Word8 0w))]; Lit (Word8 0w)])
                                                 (Con (SOME (Short «[]»)) [])
                                                 (Con (SOME (Short «::»))
                                                    [App (Arith Or (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [Lit (Word8 7w);
                                                           If
                                                             (App (Test Equal (WordT W8))
                                                                [Var (Short «v1»); Lit (Word8 16w)]) (Lit (Word8 1w))
                                                             (Lit (Word8 0w))]; Lit (Word8 64w)];
                                                     Con (SOME (Short «[]»)) []]);
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [Lit (Word8 112w);
                                                           App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [If
                                                                   (App (Test (Compare Lt) IntT)
                                                                      [Var (Short «v4»); Lit (IntLit 16)])
                                                                   (Var (Short «v4»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                                        Lit (Word8 4w)]; Lit (Word8 184w)];
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 0w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 0w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 0w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]];
                                            If
                                              (App Equality
                                                 [If (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 0w)])
                                                    (Con (SOME (Short «[]»)) [])
                                                    (Con (SOME (Short «::»))
                                                       [App (Arith Or (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [Var (Short «v1»); Lit (Word8 4w)]; Lit (Word8 64w)];
                                                        Con (SOME (Short «[]»)) []]); Con (SOME (Short «[]»)) []])
                                              (Con (SOME (Short «::»)) [Lit (Word8 64w); Con (SOME (Short «[]»)) []])
                                              (If (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 0w)])
                                                 (Con (SOME (Short «[]»)) [])
                                                 (Con (SOME (Short «::»))
                                                    [App (Arith Or (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [Var (Short «v1»); Lit (Word8 4w)]; Lit (Word8 64w)];
                                                     Con (SOME (Short «[]»)) []]))];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 15w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 146w);
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith And (WordT W8))
                                                          [Lit (Word8 112w);
                                                           App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [If
                                                                   (App (Test (Compare Lt) IntT)
                                                                      [Var (Short «v4»); Lit (IntLit 16)])
                                                                   (Var (Short «v4»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                                        Lit (Word8 4w)]; Lit (Word8 192w)]; Con (SOME (Short «[]»)) []]]]]]]]]]]]])))) -/
def x64_enc_arith_addcarry_v : v :=
  Closure (merge_env x64Prog_env_30 (merge_env mipsProg_env_70 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v1")))
          (App (ast.Arith ast.And (WordT W8))
            [Lit (Word8 (n2w 16)),
              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [If
                                (App (ast.Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 16))])
                                (Ident («namespace».Short (implode (lit "v4")))) (Lit (IntLit (int_of_num 0)))],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 7))],
                  Lit (Word8 (n2w 4))]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 4))],
                  Lit (Word8 (n2w 72))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 131)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 112)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [If
                                            (App (ast.Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                Lit (IntLit (int_of_num 16))])
                                            (Ident («namespace».Short (implode (lit "v4"))))
                                            (Lit (IntLit (int_of_num 0)))],
                                      Lit (Word8 (n2w 4))]],
                              Lit (Word8 (n2w 4))],
                          Lit (Word8 (n2w 248))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 1)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 245)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 64)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [If
                                                                        (App (ast.Test (Compare Lt) IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3"))),
                                                                            Lit (IntLit (int_of_num 16))])
                                                                        (Ident («namespace».Short (implode (lit "v3"))))
                                                                        (Lit (IntLit (int_of_num 0)))],
                                                                  Lit (Word8 (n2w 4))],
                                                              Lit (Word8 (n2w 7))],
                                                          Lit (Word8 (n2w 4))],
                                                      Lit (Word8 (n2w 2))]],
                                              App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 16)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [If
                                                                    (App (ast.Test (Compare Lt) IntT)
                                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                                        Lit (IntLit (int_of_num 16))])
                                                                    (Ident («namespace».Short (implode (lit "v2"))))
                                                                    (Lit (IntLit (int_of_num 0)))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 7))],
                                                      Lit (Word8 (n2w 4))]]],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 72))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 17)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 112)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [If
                                                                (App (ast.Test (Compare Lt) IntT)
                                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                                    Lit (IntLit (int_of_num 16))])
                                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                                (Lit (IntLit (int_of_num 0)))],
                                                          Lit (Word8 (n2w 4))]],
                                                  Lit (Word8 (n2w 4))],
                                              App (ast.Arith ast.Or (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith ast.And (WordT W8))
                                                            [Lit (Word8 (n2w 112)),
                                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [If
                                                                        (App (ast.Test (Compare Lt) IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3"))),
                                                                            Lit (IntLit (int_of_num 16))])
                                                                        (Ident («namespace».Short (implode (lit "v3"))))
                                                                        (Lit (IntLit (int_of_num 0)))],
                                                                  Lit (Word8 (n2w 4))]],
                                                          Lit (Word8 (n2w 4))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 192))]],
                                          App ListAppend
                                            [App ListAppend
                                                [App ListAppend
                                                    [If
                                                        (App (ast.Test ast.Equal (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [Lit (Word8 (n2w 112)),
                                                                If
                                                                  (App (ast.Test ast.Equal (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Lit (Word8 (n2w 16))])
                                                                  (Lit (Word8 (n2w 16))) (Lit (Word8 (n2w 0)))],
                                                            Lit (Word8 (n2w 0))])
                                                        (Con (some («namespace».Short (implode (lit "[]")))) [])
                                                        (Con (some («namespace».Short (implode (lit "::"))))
                                                          [App (ast.Arith ast.Or (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [Lit (Word8 (n2w 7)),
                                                                    If
                                                                      (App (ast.Test ast.Equal (WordT W8))
                                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                                          Lit (Word8 (n2w 16))])
                                                                      (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0)))],
                                                                Lit (Word8 (n2w 64))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith ast.And (WordT W8))
                                                                    [Lit (Word8 (n2w 112)),
                                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [If
                                                                                (App (ast.Test (Compare Lt) IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v4"))),
                                                                                    Lit (IntLit (int_of_num 16))])
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4"))))
                                                                                (Lit (IntLit (int_of_num 0)))],
                                                                          Lit (Word8 (n2w 4))]],
                                                                  Lit (Word8 (n2w 4))],
                                                              Lit (Word8 (n2w 184))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 0)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 0)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 0)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]],
                                                  If
                                                    (App Equality
                                                      [If
                                                          (App (ast.Test ast.Equal (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1"))),
                                                              Lit (Word8 (n2w 0))])
                                                          (Con (some («namespace».Short (implode (lit "[]")))) [])
                                                          (Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.Or (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Lit (Word8 (n2w 4))],
                                                                  Lit (Word8 (n2w 64))],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []])
                                                    (Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 64)),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []])
                                                    (If
                                                      (App (ast.Test ast.Equal (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                          Lit (Word8 (n2w 0))])
                                                      (Con (some («namespace».Short (implode (lit "[]")))) [])
                                                      (Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (Word8 (n2w 4))],
                                                              Lit (Word8 (n2w 64))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 15)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 146)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith ast.And (WordT W8))
                                                                    [Lit (Word8 (n2w 112)),
                                                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [If
                                                                                (App (ast.Test (Compare Lt) IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v4"))),
                                                                                    Lit (IntLit (int_of_num 16))])
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4"))))
                                                                                (Lit (IntLit (int_of_num 0)))],
                                                                          Lit (Word8 (n2w 4))]],
                                                                  Lit (Word8 (n2w 4))],
                                                              Lit (Word8 (n2w 192))],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]))))

/- HOL4: x64Prog_env_31 = write «x64_enc_arith_addcarry» x64_enc_arith_addcarry_v x64Prog_env_30 -/
def x64Prog_env_31 : sem_env v :=
  write (implode (lit "x64_enc_arith_addcarry")) x64_enc_arith_addcarry_v x64Prog_env_30

/- HOL4: x64_enc_arith_longmul_v =
  Closure (merge_env x64Prog_env_31 (merge_env mipsProg_env_70 init_env)) «v1»
    (Con (SOME (Short «::»))
       [App (Arith Or (WordT W8))
          [App (Arith (Shift Lsr) (WordT W8))
             [App (Arith And (WordT W8))
                [Lit (Word8 16w);
                 App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                               (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)];
           Lit (Word8 72w)];
        Con (SOME (Short «::»))
          [Lit (Word8 247w);
           Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 112w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                               (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 224w)];
              Con (SOME (Short «[]»)) []]]]) -/
def x64_enc_arith_longmul_v : v :=
  Closure (merge_env x64Prog_env_31 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [App (ast.Arith ast.Or (WordT W8))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 16)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [If
                                      (App (ast.Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))])
                                      (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 7))],
                        Lit (Word8 (n2w 4))]],
                Lit (Word8 (n2w 4))],
            Lit (Word8 (n2w 72))],
        Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 247)),
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 112)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [If
                                      (App (ast.Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))])
                                      (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 224))],
                Con (some («namespace».Short (implode (lit "[]")))) []]]])

/- HOL4: x64Prog_env_32 = write «x64_enc_arith_longmul» x64_enc_arith_longmul_v x64Prog_env_31 -/
def x64Prog_env_32 : sem_env v :=
  write (implode (lit "x64_enc_arith_longmul")) x64_enc_arith_longmul_v x64Prog_env_31

/- HOL4: x64_enc_arith_longdiv_v =
  Closure (merge_env x64Prog_env_32 (merge_env mipsProg_env_70 init_env)) «v1»
    (Con (SOME (Short «::»))
       [App (Arith Or (WordT W8))
          [App (Arith (Shift Lsr) (WordT W8))
             [App (Arith And (WordT W8))
                [Lit (Word8 16w);
                 App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                               (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)];
           Lit (Word8 72w)];
        Con (SOME (Short «::»))
          [Lit (Word8 247w);
           Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 112w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                               (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 240w)];
              Con (SOME (Short «[]»)) []]]]) -/
def x64_enc_arith_longdiv_v : v :=
  Closure (merge_env x64Prog_env_32 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [App (ast.Arith ast.Or (WordT W8))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 16)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [If
                                      (App (ast.Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))])
                                      (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 7))],
                        Lit (Word8 (n2w 4))]],
                Lit (Word8 (n2w 4))],
            Lit (Word8 (n2w 72))],
        Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 247)),
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 112)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [If
                                      (App (ast.Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))])
                                      (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 240))],
                Con (some («namespace».Short (implode (lit "[]")))) []]]])

/- HOL4: x64Prog_env_33 = write «x64_enc_arith_longdiv» x64_enc_arith_longdiv_v x64Prog_env_32 -/
def x64Prog_env_33 : sem_env v :=
  write (implode (lit "x64_enc_arith_longdiv")) x64_enc_arith_longdiv_v x64Prog_env_32

/- HOL4: x64_enc_arith_div_v =
  Closure (merge_env x64Prog_env_33 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2» (Fun «v3» (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))) -/
def x64_enc_arith_div_v : v :=
  Closure (merge_env x64Prog_env_33 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []])))

/- HOL4: x64Prog_env_34 = write «x64_enc_arith_div» x64_enc_arith_div_v x64Prog_env_33 -/
def x64Prog_env_34 : sem_env v := write (implode (lit "x64_enc_arith_div")) x64_enc_arith_div_v x64Prog_env_33

/- HOL4: x64_enc_arith_ror_imm_v =
  Closure (merge_env x64Prog_env_34 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                   (Lit (IntLit 0))]; Lit (Word8 4w)])
          (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v4»)])
             (If (App (Test Equal (WordT W64)) [Var (Short «v1»); Lit (Word64 1w)])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                          Lit (Word8 4w)]; Lit (Word8 72w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 209w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                             Lit (Word8 200w)]; Con (SOME (Short «[]»)) []]]])
                (If
                   (Log Andalso
                      (App Opapp
                         [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                          Var (Short «v1»)])
                      (App Opapp
                         [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)]; Lit (Word64 127w)]))
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 16w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                   Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 193w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                                Lit (Word8 200w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                   (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []])))))) -/
def x64_enc_arith_ror_imm_v : v :=
  Closure (merge_env x64Prog_env_34 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App (ast.Arith (ast.Shift Lsl) (WordT W8))
          [App (FromTo IntT (WordT W8))
              [If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))])
                  (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))],
            Lit (Word8 (n2w 4))])
        (Let (some (implode (lit "v1")))
          (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))])
          (If
            (App (ast.Test ast.Equal (WordT W64))
              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 1))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 72))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 209)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 200))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
            (If
              (Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                        Lit (Word64 (n2w 18446744073709551488))],
                    Ident («namespace».Short (implode (lit "v1")))])
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Lit (Word64 (n2w 127))]))
              (Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 72))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 193)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 200))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 255)),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]))))))

/- HOL4: x64Prog_env_35 = write «x64_enc_arith_ror_imm» x64_enc_arith_ror_imm_v x64Prog_env_34 -/
def x64Prog_env_35 : sem_env v :=
  write (implode (lit "x64_enc_arith_ror_imm")) x64_enc_arith_ror_imm_v x64Prog_env_34

/- HOL4: x64_enc_arith_asr_imm_v =
  Closure (merge_env x64Prog_env_35 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                   (Lit (IntLit 0))]; Lit (Word8 4w)])
          (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v4»)])
             (If (App (Test Equal (WordT W64)) [Var (Short «v1»); Lit (Word64 1w)])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                          Lit (Word8 4w)]; Lit (Word8 72w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 209w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                             Lit (Word8 248w)]; Con (SOME (Short «[]»)) []]]])
                (If
                   (Log Andalso
                      (App Opapp
                         [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                          Var (Short «v1»)])
                      (App Opapp
                         [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)]; Lit (Word64 127w)]))
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 16w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                   Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 193w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                                Lit (Word8 248w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                   (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []])))))) -/
def x64_enc_arith_asr_imm_v : v :=
  Closure (merge_env x64Prog_env_35 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App (ast.Arith (ast.Shift Lsl) (WordT W8))
          [App (FromTo IntT (WordT W8))
              [If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))])
                  (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))],
            Lit (Word8 (n2w 4))])
        (Let (some (implode (lit "v1")))
          (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))])
          (If
            (App (ast.Test ast.Equal (WordT W64))
              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 1))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 72))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 209)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 248))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
            (If
              (Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                        Lit (Word64 (n2w 18446744073709551488))],
                    Ident («namespace».Short (implode (lit "v1")))])
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Lit (Word64 (n2w 127))]))
              (Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 72))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 193)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 248))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 255)),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]))))))

/- HOL4: x64Prog_env_36 = write «x64_enc_arith_asr_imm» x64_enc_arith_asr_imm_v x64Prog_env_35 -/
def x64Prog_env_36 : sem_env v :=
  write (implode (lit "x64_enc_arith_asr_imm")) x64_enc_arith_asr_imm_v x64Prog_env_35

/- HOL4: x64_enc_arith_lsr_imm_v =
  Closure (merge_env x64Prog_env_36 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                   (Lit (IntLit 0))]; Lit (Word8 4w)])
          (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v4»)])
             (If (App (Test Equal (WordT W64)) [Var (Short «v1»); Lit (Word64 1w)])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                          Lit (Word8 4w)]; Lit (Word8 72w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 209w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                             Lit (Word8 232w)]; Con (SOME (Short «[]»)) []]]])
                (If
                   (Log Andalso
                      (App Opapp
                         [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                          Var (Short «v1»)])
                      (App Opapp
                         [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)]; Lit (Word64 127w)]))
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 16w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                   Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 193w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                                Lit (Word8 232w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                   (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []])))))) -/
def x64_enc_arith_lsr_imm_v : v :=
  Closure (merge_env x64Prog_env_36 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App (ast.Arith (ast.Shift Lsl) (WordT W8))
          [App (FromTo IntT (WordT W8))
              [If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))])
                  (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))],
            Lit (Word8 (n2w 4))])
        (Let (some (implode (lit "v1")))
          (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))])
          (If
            (App (ast.Test ast.Equal (WordT W64))
              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 1))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 72))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 209)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 232))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
            (If
              (Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                        Lit (Word64 (n2w 18446744073709551488))],
                    Ident («namespace».Short (implode (lit "v1")))])
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Lit (Word64 (n2w 127))]))
              (Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 72))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 193)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 232))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 255)),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]))))))

/- HOL4: x64Prog_env_37 = write «x64_enc_arith_lsr_imm» x64_enc_arith_lsr_imm_v x64Prog_env_36 -/
def x64Prog_env_37 : sem_env v :=
  write (implode (lit "x64_enc_arith_lsr_imm")) x64_enc_arith_lsr_imm_v x64Prog_env_36

/- HOL4: x64_enc_arith_lsl_imm_v =
  Closure (merge_env x64Prog_env_37 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                   (Lit (IntLit 0))]; Lit (Word8 4w)])
          (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v4»)])
             (If (App (Test Equal (WordT W64)) [Var (Short «v1»); Lit (Word64 1w)])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                          Lit (Word8 4w)]; Lit (Word8 72w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 209w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                             Lit (Word8 224w)]; Con (SOME (Short «[]»)) []]]])
                (If
                   (Log Andalso
                      (App Opapp
                         [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                          Var (Short «v1»)])
                      (App Opapp
                         [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)]; Lit (Word64 127w)]))
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 16w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                   Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 193w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                                Lit (Word8 224w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                   (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []])))))) -/
def x64_enc_arith_lsl_imm_v : v :=
  Closure (merge_env x64Prog_env_37 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App (ast.Arith (ast.Shift Lsl) (WordT W8))
          [App (FromTo IntT (WordT W8))
              [If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))])
                  (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))],
            Lit (Word8 (n2w 4))])
        (Let (some (implode (lit "v1")))
          (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))])
          (If
            (App (ast.Test ast.Equal (WordT W64))
              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 1))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 72))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 209)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 224))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
            (If
              (Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                        Lit (Word64 (n2w 18446744073709551488))],
                    Ident («namespace».Short (implode (lit "v1")))])
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Lit (Word64 (n2w 127))]))
              (Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 72))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 193)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 224))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 255)),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]))))))

/- HOL4: x64Prog_env_38 = write «x64_enc_arith_lsl_imm» x64_enc_arith_lsl_imm_v x64Prog_env_37 -/
def x64Prog_env_38 : sem_env v :=
  write (implode (lit "x64_enc_arith_lsl_imm")) x64_enc_arith_lsl_imm_v x64Prog_env_37

/- HOL4: x64_enc_arith_ror_reg_v =
  Closure (merge_env x64Prog_env_38 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 16w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                     (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
              Con (SOME (Short «::»))
                [Lit (Word8 211w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                     (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       Lit (Word8 200w)]; Con (SOME (Short «[]»)) []]]])
          (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))) -/
def x64_enc_arith_ror_reg_v : v :=
  Closure (merge_env x64Prog_env_38 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If (App (ast.Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 16)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v1"))))
                                          (Lit (IntLit (int_of_num 0)))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 7))],
                            Lit (Word8 (n2w 4))]],
                    Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 72))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 211)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 112)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v1"))))
                                          (Lit (IntLit (int_of_num 0)))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 200))],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]])
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []])))

/- HOL4: x64Prog_env_39 = write «x64_enc_arith_ror_reg» x64_enc_arith_ror_reg_v x64Prog_env_38 -/
def x64Prog_env_39 : sem_env v :=
  write (implode (lit "x64_enc_arith_ror_reg")) x64_enc_arith_ror_reg_v x64Prog_env_38

/- HOL4: x64_enc_arith_asr_reg_v =
  Closure (merge_env x64Prog_env_39 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 16w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                     (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
              Con (SOME (Short «::»))
                [Lit (Word8 211w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                     (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       Lit (Word8 248w)]; Con (SOME (Short «[]»)) []]]])
          (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))) -/
def x64_enc_arith_asr_reg_v : v :=
  Closure (merge_env x64Prog_env_39 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If (App (ast.Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 16)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v1"))))
                                          (Lit (IntLit (int_of_num 0)))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 7))],
                            Lit (Word8 (n2w 4))]],
                    Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 72))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 211)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 112)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v1"))))
                                          (Lit (IntLit (int_of_num 0)))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 248))],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]])
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []])))

/- HOL4: x64Prog_env_40 = write «x64_enc_arith_asr_reg» x64_enc_arith_asr_reg_v x64Prog_env_39 -/
def x64Prog_env_40 : sem_env v :=
  write (implode (lit "x64_enc_arith_asr_reg")) x64_enc_arith_asr_reg_v x64Prog_env_39

/- HOL4: x64_enc_arith_lsr_reg_v =
  Closure (merge_env x64Prog_env_40 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 16w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                     (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
              Con (SOME (Short «::»))
                [Lit (Word8 211w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                     (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       Lit (Word8 232w)]; Con (SOME (Short «[]»)) []]]])
          (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))) -/
def x64_enc_arith_lsr_reg_v : v :=
  Closure (merge_env x64Prog_env_40 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If (App (ast.Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 16)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v1"))))
                                          (Lit (IntLit (int_of_num 0)))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 7))],
                            Lit (Word8 (n2w 4))]],
                    Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 72))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 211)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 112)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v1"))))
                                          (Lit (IntLit (int_of_num 0)))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 232))],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]])
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []])))

/- HOL4: x64Prog_env_41 = write «x64_enc_arith_lsr_reg» x64_enc_arith_lsr_reg_v x64Prog_env_40 -/
def x64Prog_env_41 : sem_env v :=
  write (implode (lit "x64_enc_arith_lsr_reg")) x64_enc_arith_lsr_reg_v x64Prog_env_40

/- HOL4: x64_enc_arith_lsl_reg_v =
  Closure (merge_env x64Prog_env_41 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 16w);
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                     (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
              Con (SOME (Short «::»))
                [Lit (Word8 211w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                     (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       Lit (Word8 224w)]; Con (SOME (Short «[]»)) []]]])
          (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))) -/
def x64_enc_arith_lsl_reg_v : v :=
  Closure (merge_env x64Prog_env_41 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If (App (ast.Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 16)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v1"))))
                                          (Lit (IntLit (int_of_num 0)))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 7))],
                            Lit (Word8 (n2w 4))]],
                    Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 72))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 211)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 112)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v1"))))
                                          (Lit (IntLit (int_of_num 0)))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 224))],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]])
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []])))

/- HOL4: x64Prog_env_42 = write «x64_enc_arith_lsl_reg» x64_enc_arith_lsl_reg_v x64Prog_env_41 -/
def x64Prog_env_42 : sem_env v :=
  write (implode (lit "x64_enc_arith_lsl_reg")) x64_enc_arith_lsl_reg_v x64Prog_env_41

/- HOL4: x64_enc_arith_add_imm_v =
  Closure (merge_env x64Prog_env_42 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                   (Lit (IntLit 0))]; Lit (Word8 4w)])
          (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v4»)])
             (If
                (Log Andalso
                   (App Opapp
                      [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                       Var (Short «v1»)])
                   (App Opapp
                      [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)]; Lit (Word64 127w)]))
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                          Lit (Word8 4w)]; Lit (Word8 72w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 131w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                             Lit (Word8 192w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                         Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                (If
                   (Log Orelse (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                      (App (Test (Compare Geq) IntT) [Var (Short «v3»); Lit (IntLit 16)]))
                   (If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v1»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
                         [Lit (Word8 72w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 5w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v1»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]])
                      (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))
                   (If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v1»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 16w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                      Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 129w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                                   Lit (Word8 192w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 255w);
                                                           App (Arith (Shift Lsr) (WordT W64))
                                                             [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]]])
                      (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))))))) -/
def x64_enc_arith_add_imm_v : v :=
  Closure (merge_env x64Prog_env_42 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App (ast.Arith (ast.Shift Lsl) (WordT W8))
          [App (FromTo IntT (WordT W8))
              [If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))])
                  (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))],
            Lit (Word8 (n2w 4))])
        (Let (some (implode (lit "v1")))
          (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))])
          (If
            (Log Andalso
              (App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                      Lit (Word64 (n2w 18446744073709551488))],
                  Ident («namespace».Short (implode (lit "v1")))])
              (App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Lit (Word64 (n2w 127))]))
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 72))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 131)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 192))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 255)), Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (If
              (Log Orelse
                (App (ast.Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                (App (ast.Test (Compare Geq) IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))]))
              (If
                (Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Lit (Word64 (n2w 18446744071562067968))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 2147483647))]))
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 72)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 5)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 255)), Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 255)),
                                                    App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v1"))),
                                                        Lit (Word64 (n2w 8))]],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 255)),
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 16))]],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 255)),
                                                            App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                                Lit (Word64 (n2w 24))]],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]))
              (If
                (Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Lit (Word64 (n2w 18446744071562067968))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 2147483647))]))
                (Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 16)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 72))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 129)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 192))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 255)),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 255)),
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 8))]],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 255)),
                                                            App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                                Lit (Word64 (n2w 16))]],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 255)),
                                                                App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                                    Lit (Word64 (n2w 24))]],
                                                            Lit (Word64 (n2w 0))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []])))))))

/- HOL4: x64Prog_env_43 = write «x64_enc_arith_add_imm» x64_enc_arith_add_imm_v x64Prog_env_42 -/
def x64Prog_env_43 : sem_env v :=
  write (implode (lit "x64_enc_arith_add_imm")) x64_enc_arith_add_imm_v x64Prog_env_42

/- HOL4: x64_enc_arith_sub_imm_v =
  Closure (merge_env x64Prog_env_43 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                   (Lit (IntLit 0))]; Lit (Word8 4w)])
          (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v4»)])
             (If
                (Log Andalso
                   (App Opapp
                      [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                       Var (Short «v1»)])
                   (App Opapp
                      [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)]; Lit (Word64 127w)]))
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                          Lit (Word8 4w)]; Lit (Word8 72w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 131w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                             Lit (Word8 232w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                         Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                (If
                   (Log Orelse (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                      (App (Test (Compare Geq) IntT) [Var (Short «v3»); Lit (IntLit 16)]))
                   (If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v1»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
                         [Lit (Word8 72w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 45w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v1»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]])
                      (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))
                   (If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v1»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 16w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                      Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 129w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                                   Lit (Word8 232w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 255w);
                                                           App (Arith (Shift Lsr) (WordT W64))
                                                             [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]]])
                      (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))))))) -/
def x64_enc_arith_sub_imm_v : v :=
  Closure (merge_env x64Prog_env_43 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App (ast.Arith (ast.Shift Lsl) (WordT W8))
          [App (FromTo IntT (WordT W8))
              [If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))])
                  (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))],
            Lit (Word8 (n2w 4))])
        (Let (some (implode (lit "v1")))
          (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))])
          (If
            (Log Andalso
              (App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                      Lit (Word64 (n2w 18446744073709551488))],
                  Ident («namespace».Short (implode (lit "v1")))])
              (App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Lit (Word64 (n2w 127))]))
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 72))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 131)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 232))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 255)), Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (If
              (Log Orelse
                (App (ast.Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                (App (ast.Test (Compare Geq) IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))]))
              (If
                (Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Lit (Word64 (n2w 18446744071562067968))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 2147483647))]))
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 72)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 45)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 255)), Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 255)),
                                                    App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v1"))),
                                                        Lit (Word64 (n2w 8))]],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 255)),
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 16))]],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 255)),
                                                            App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                                Lit (Word64 (n2w 24))]],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]))
              (If
                (Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Lit (Word64 (n2w 18446744071562067968))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 2147483647))]))
                (Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 16)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 72))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 129)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 232))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 255)),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 255)),
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 8))]],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 255)),
                                                            App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                                Lit (Word64 (n2w 16))]],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 255)),
                                                                App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                                    Lit (Word64 (n2w 24))]],
                                                            Lit (Word64 (n2w 0))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []])))))))

/- HOL4: x64Prog_env_44 = write «x64_enc_arith_sub_imm» x64_enc_arith_sub_imm_v x64Prog_env_43 -/
def x64Prog_env_44 : sem_env v :=
  write (implode (lit "x64_enc_arith_sub_imm")) x64_enc_arith_sub_imm_v x64Prog_env_43

/- HOL4: x64_enc_arith_and_imm_v =
  Closure (merge_env x64Prog_env_44 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                   (Lit (IntLit 0))]; Lit (Word8 4w)])
          (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v4»)])
             (If
                (Log Andalso
                   (App Opapp
                      [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                       Var (Short «v1»)])
                   (App Opapp
                      [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)]; Lit (Word64 127w)]))
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                          Lit (Word8 4w)]; Lit (Word8 72w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 131w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                             Lit (Word8 224w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                         Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                (If
                   (Log Orelse (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                      (App (Test (Compare Geq) IntT) [Var (Short «v3»); Lit (IntLit 16)]))
                   (If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v1»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
                         [Lit (Word8 72w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 37w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v1»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]])
                      (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))
                   (If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v1»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 16w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                      Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 129w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                                   Lit (Word8 224w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 255w);
                                                           App (Arith (Shift Lsr) (WordT W64))
                                                             [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]]])
                      (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))))))) -/
def x64_enc_arith_and_imm_v : v :=
  Closure (merge_env x64Prog_env_44 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App (ast.Arith (ast.Shift Lsl) (WordT W8))
          [App (FromTo IntT (WordT W8))
              [If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))])
                  (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))],
            Lit (Word8 (n2w 4))])
        (Let (some (implode (lit "v1")))
          (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))])
          (If
            (Log Andalso
              (App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                      Lit (Word64 (n2w 18446744073709551488))],
                  Ident («namespace».Short (implode (lit "v1")))])
              (App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Lit (Word64 (n2w 127))]))
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 72))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 131)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 224))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 255)), Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (If
              (Log Orelse
                (App (ast.Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                (App (ast.Test (Compare Geq) IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))]))
              (If
                (Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Lit (Word64 (n2w 18446744071562067968))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 2147483647))]))
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 72)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 37)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 255)), Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 255)),
                                                    App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v1"))),
                                                        Lit (Word64 (n2w 8))]],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 255)),
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 16))]],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 255)),
                                                            App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                                Lit (Word64 (n2w 24))]],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]))
              (If
                (Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Lit (Word64 (n2w 18446744071562067968))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 2147483647))]))
                (Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 16)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 72))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 129)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 224))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 255)),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 255)),
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 8))]],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 255)),
                                                            App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                                Lit (Word64 (n2w 16))]],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 255)),
                                                                App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                                    Lit (Word64 (n2w 24))]],
                                                            Lit (Word64 (n2w 0))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []])))))))

/- HOL4: x64Prog_env_45 = write «x64_enc_arith_and_imm» x64_enc_arith_and_imm_v x64Prog_env_44 -/
def x64Prog_env_45 : sem_env v :=
  write (implode (lit "x64_enc_arith_and_imm")) x64_enc_arith_and_imm_v x64Prog_env_44

/- HOL4: x64_enc_arith_or_imm_v =
  Closure (merge_env x64Prog_env_45 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                   (Lit (IntLit 0))]; Lit (Word8 4w)])
          (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v4»)])
             (If
                (Log Andalso
                   (App Opapp
                      [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                       Var (Short «v1»)])
                   (App Opapp
                      [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)]; Lit (Word64 127w)]))
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                          Lit (Word8 4w)]; Lit (Word8 72w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 131w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                             Lit (Word8 200w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                         Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                (If
                   (Log Orelse (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                      (App (Test (Compare Geq) IntT) [Var (Short «v3»); Lit (IntLit 16)]))
                   (If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v1»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
                         [Lit (Word8 72w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 13w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v1»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]])
                      (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))
                   (If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v1»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 16w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                      Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 129w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                                   Lit (Word8 200w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 255w);
                                                           App (Arith (Shift Lsr) (WordT W64))
                                                             [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]]])
                      (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))))))) -/
def x64_enc_arith_or_imm_v : v :=
  Closure (merge_env x64Prog_env_45 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App (ast.Arith (ast.Shift Lsl) (WordT W8))
          [App (FromTo IntT (WordT W8))
              [If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))])
                  (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))],
            Lit (Word8 (n2w 4))])
        (Let (some (implode (lit "v1")))
          (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))])
          (If
            (Log Andalso
              (App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                      Lit (Word64 (n2w 18446744073709551488))],
                  Ident («namespace».Short (implode (lit "v1")))])
              (App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Lit (Word64 (n2w 127))]))
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 72))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 131)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 200))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 255)), Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (If
              (Log Orelse
                (App (ast.Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                (App (ast.Test (Compare Geq) IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))]))
              (If
                (Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Lit (Word64 (n2w 18446744071562067968))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 2147483647))]))
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 72)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 13)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 255)), Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 255)),
                                                    App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v1"))),
                                                        Lit (Word64 (n2w 8))]],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 255)),
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 16))]],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 255)),
                                                            App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                                Lit (Word64 (n2w 24))]],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]))
              (If
                (Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Lit (Word64 (n2w 18446744071562067968))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "word_le_1")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 2147483647))]))
                (Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 16)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 72))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 129)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 200))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 255)),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 255)),
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 8))]],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 255)),
                                                            App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                                Lit (Word64 (n2w 16))]],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 255)),
                                                                App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                                    Lit (Word64 (n2w 24))]],
                                                            Lit (Word64 (n2w 0))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []])))))))

/- HOL4: x64Prog_env_46 = write «x64_enc_arith_or_imm» x64_enc_arith_or_imm_v x64Prog_env_45 -/
def x64Prog_env_46 : sem_env v :=
  write (implode (lit "x64_enc_arith_or_imm")) x64_enc_arith_or_imm_v x64Prog_env_45

/- HOL4: x64_enc_arith_xor_imm_v =
  Closure (merge_env x64Prog_env_46 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                   (Lit (IntLit 0))]; Lit (Word8 4w)])
          (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v4»)])
             (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit (-1))])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                          Lit (Word8 4w)]; Lit (Word8 72w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 247w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                             Lit (Word8 208w)]; Con (SOME (Short «[]»)) []]]])
                (If
                   (Log Andalso
                      (App Opapp
                         [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                          Var (Short «v1»)])
                      (App Opapp
                         [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)]; Lit (Word64 127w)]))
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 16w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                   Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 131w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)]; Lit (Word8 4w)];
                                Lit (Word8 240w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                   (If
                      (Log Orelse (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                         (App (Test (Compare Geq) IntT) [Var (Short «v3»); Lit (IntLit 16)]))
                      (If
                         (Log Andalso
                            (App Opapp
                               [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                Var (Short «v1»)])
                            (App Opapp
                               [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                                Lit (Word64 0x7FFFFFFFw)]))
                         (Con (SOME (Short «::»))
                            [Lit (Word8 72w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 53w);
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 255w);
                                                           App (Arith (Shift Lsr) (WordT W64))
                                                             [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]])
                         (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]))
                      (If
                         (Log Andalso
                            (App Opapp
                               [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                Var (Short «v1»)])
                            (App Opapp
                               [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                                Lit (Word64 0x7FFFFFFFw)]))
                         (Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 16w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                         Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                             Con (SOME (Short «::»))
                               [Lit (Word8 129w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                         Lit (Word8 4w)]; Lit (Word8 240w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v1»)];
                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 255w);
                                                           App (Arith (Shift Lsr) (WordT W64))
                                                             [Var (Short «v1»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)];
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [Lit (Word64 255w);
                                                              App (Arith (Shift Lsr) (WordT W64))
                                                                [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                                  Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]]])
                         (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []])))))))) -/
def x64_enc_arith_xor_imm_v : v :=
  Closure (merge_env x64Prog_env_46 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App (ast.Arith (ast.Shift Lsl) (WordT W8))
          [App (FromTo IntT (WordT W8))
              [If
                  (App (ast.Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))])
                  (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))],
            Lit (Word8 (n2w 4))])
        (Let (some (implode (lit "v1")))
          (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))])
          (If
            (App (ast.Test ast.Equal IntT)
              [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (-int_of_num 1))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 72))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 247)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 208))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
            (If
              (Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                        Lit (Word64 (n2w 18446744073709551488))],
                    Ident («namespace».Short (implode (lit "v1")))])
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Lit (Word64 (n2w 127))]))
              (Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 72))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 131)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 240))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 255)),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (If
                (Log Orelse
                  (App (ast.Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                  (App (ast.Test (Compare Geq) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))]))
                (If
                  (Log Andalso
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "arm8Prog"))
                                («namespace».Short (implode (lit "word_le_1")))),
                            Lit (Word64 (n2w 18446744071562067968))],
                        Ident («namespace».Short (implode (lit "v1")))])
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "arm8Prog"))
                                («namespace».Short (implode (lit "word_le_1")))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Lit (Word64 (n2w 2147483647))]))
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 72)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 53)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 255)),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 255)),
                                                      App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                          Lit (Word64 (n2w 8))]],
                                                  Lit (Word64 (n2w 0))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 255)),
                                                          App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v1"))),
                                                              Lit (Word64 (n2w 16))]],
                                                      Lit (Word64 (n2w 0))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [Lit (Word64 (n2w 255)),
                                                              App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (Word64 (n2w 24))]],
                                                          Lit (Word64 (n2w 0))]]],
                                              Lit (Word8 (n2w 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]))
                (If
                  (Log Andalso
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "arm8Prog"))
                                («namespace».Short (implode (lit "word_le_1")))),
                            Lit (Word64 (n2w 18446744071562067968))],
                        Ident («namespace».Short (implode (lit "v1")))])
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "arm8Prog"))
                                («namespace».Short (implode (lit "word_le_1")))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Lit (Word64 (n2w 2147483647))]))
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 16)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                      Lit (Word8 (n2w 4))]],
                              Lit (Word8 (n2w 4))],
                          Lit (Word8 (n2w 72))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 129)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 240))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 255)),
                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 0))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 255)),
                                                          App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v1"))),
                                                              Lit (Word64 (n2w 8))]],
                                                      Lit (Word64 (n2w 0))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [Lit (Word64 (n2w 255)),
                                                              App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (Word64 (n2w 16))]],
                                                          Lit (Word64 (n2w 0))]]],
                                              Lit (Word8 (n2w 0))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.And (WordT W64))
                                                                [Lit (Word64 (n2w 255)),
                                                                  App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Lit (Word64 (n2w 24))]],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]))))))))

/- HOL4: x64Prog_env_47 = write «x64_enc_arith_xor_imm» x64_enc_arith_xor_imm_v x64Prog_env_46 -/
def x64Prog_env_47 : sem_env v :=
  write (implode (lit "x64_enc_arith_xor_imm")) x64_enc_arith_xor_imm_v x64Prog_env_46

/- HOL4: x64_enc_arith_add_reg_v =
  Closure (merge_env x64Prog_env_47 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [App (Arith Or (WordT W8))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 16w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                  (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)];
              App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 16w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                             Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
           Con (SOME (Short «::»))
             [Lit (Word8 1w);
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 112w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                  (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 112w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                          Lit (Word8 3w)]; Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]])) -/
def x64_enc_arith_add_reg_v : v :=
  Closure (merge_env x64Prog_env_47 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [App (ast.Arith ast.Or (WordT W8))
            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                [App (ast.Arith ast.And (WordT W8))
                    [Lit (Word8 (n2w 16)),
                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [If
                                        (App (ast.Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Lit (IntLit (int_of_num 16))])
                                        (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 7))],
                          Lit (Word8 (n2w 4))]],
                  Lit (Word8 (n2w 4))],
              App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 2))],
                  Lit (Word8 (n2w 72))]],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 1)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 112)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [If
                                        (App (ast.Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Lit (IntLit (int_of_num 16))])
                                        (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))]],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 192))]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]]))

/- HOL4: x64Prog_env_48 = write «x64_enc_arith_add_reg» x64_enc_arith_add_reg_v x64Prog_env_47 -/
def x64Prog_env_48 : sem_env v :=
  write (implode (lit "x64_enc_arith_add_reg")) x64_enc_arith_add_reg_v x64Prog_env_47

/- HOL4: x64_enc_arith_sub_reg_v =
  Closure (merge_env x64Prog_env_48 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [App (Arith Or (WordT W8))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 16w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                  (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)];
              App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 16w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                             Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
           Con (SOME (Short «::»))
             [Lit (Word8 41w);
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 112w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                  (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 112w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                          Lit (Word8 3w)]; Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]])) -/
def x64_enc_arith_sub_reg_v : v :=
  Closure (merge_env x64Prog_env_48 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [App (ast.Arith ast.Or (WordT W8))
            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                [App (ast.Arith ast.And (WordT W8))
                    [Lit (Word8 (n2w 16)),
                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [If
                                        (App (ast.Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Lit (IntLit (int_of_num 16))])
                                        (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 7))],
                          Lit (Word8 (n2w 4))]],
                  Lit (Word8 (n2w 4))],
              App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 2))],
                  Lit (Word8 (n2w 72))]],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 41)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 112)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [If
                                        (App (ast.Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Lit (IntLit (int_of_num 16))])
                                        (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))]],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 192))]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]]))

/- HOL4: x64Prog_env_49 = write «x64_enc_arith_sub_reg» x64_enc_arith_sub_reg_v x64Prog_env_48 -/
def x64Prog_env_49 : sem_env v :=
  write (implode (lit "x64_enc_arith_sub_reg")) x64_enc_arith_sub_reg_v x64Prog_env_48

/- HOL4: x64_enc_arith_and_reg_v =
  Closure (merge_env x64Prog_env_49 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [App (Arith Or (WordT W8))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 16w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                  (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)];
              App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 16w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                             Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
           Con (SOME (Short «::»))
             [Lit (Word8 33w);
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 112w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                  (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 112w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                          Lit (Word8 3w)]; Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]])) -/
def x64_enc_arith_and_reg_v : v :=
  Closure (merge_env x64Prog_env_49 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [App (ast.Arith ast.Or (WordT W8))
            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                [App (ast.Arith ast.And (WordT W8))
                    [Lit (Word8 (n2w 16)),
                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [If
                                        (App (ast.Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Lit (IntLit (int_of_num 16))])
                                        (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 7))],
                          Lit (Word8 (n2w 4))]],
                  Lit (Word8 (n2w 4))],
              App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 2))],
                  Lit (Word8 (n2w 72))]],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 33)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 112)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [If
                                        (App (ast.Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Lit (IntLit (int_of_num 16))])
                                        (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))]],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 192))]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]]))

/- HOL4: x64Prog_env_50 = write «x64_enc_arith_and_reg» x64_enc_arith_and_reg_v x64Prog_env_49 -/
def x64Prog_env_50 : sem_env v :=
  write (implode (lit "x64_enc_arith_and_reg")) x64_enc_arith_and_reg_v x64Prog_env_49

/- HOL4: x64_enc_arith_or_reg_v =
  Closure (merge_env x64Prog_env_50 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Let (SOME «v2»)
             (App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [If (App (Test (Compare Lt) IntT) [Var (Short «v5»); Lit (IntLit 16)]) (Var (Short «v5»))
                      (Lit (IntLit 0))]; Lit (Word8 4w)])
             (Let (SOME «v1»)
                (App (Arith (Shift Lsl) (WordT W8))
                   [App (FromTo IntT (WordT W8))
                      [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)]) (Var (Short «v3»))
                         (Lit (IntLit 0))]; Lit (Word8 4w)])
                (If (App (Test Equal IntT) [Var (Short «v4»); Var (Short «v5»)])
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 16w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v1»); Lit (Word8 7w)];
                                   Lit (Word8 4w)]]; Lit (Word8 4w)];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 16w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                         Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
                       Con (SOME (Short «::»))
                         [Lit (Word8 137w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v1»)]; Lit (Word8 4w)];
                                App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 192w)]];
                             Con (SOME (Short «[]»)) []]]])
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 16w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v1»); Lit (Word8 7w)];
                                   Lit (Word8 4w)]]; Lit (Word8 4w)];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 16w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 7w)];
                                         Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
                       Con (SOME (Short «::»))
                         [Lit (Word8 9w);
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v1»)]; Lit (Word8 4w)];
                                App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                         Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 192w)]];
                             Con (SOME (Short «[]»)) []]]])))))) -/
def x64_enc_arith_or_reg_v : v :=
  Closure (merge_env x64Prog_env_50 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Let (some (implode (lit "v2")))
          (App (ast.Arith (ast.Shift Lsl) (WordT W8))
            [App (FromTo IntT (WordT W8))
                [If
                    (App (ast.Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 16))])
                    (Ident («namespace».Short (implode (lit "v5")))) (Lit (IntLit (int_of_num 0)))],
              Lit (Word8 (n2w 4))])
          (Let (some (implode (lit "v1")))
            (App (ast.Arith (ast.Shift Lsl) (WordT W8))
              [App (FromTo IntT (WordT W8))
                  [If
                      (App (ast.Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 16))])
                      (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))],
                Lit (Word8 (n2w 4))])
            (If
              (App (ast.Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v5")))])
              (Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 16)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                          Lit (Word8 (n2w 4))]],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 2))],
                          Lit (Word8 (n2w 72))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 137)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v1")))],
                                  Lit (Word8 (n2w 4))],
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 192))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
              (Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 16)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 7))],
                                          Lit (Word8 (n2w 4))]],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 2))],
                          Lit (Word8 (n2w 72))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 9)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v1")))],
                                  Lit (Word8 (n2w 4))],
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 192))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]))))))

/- HOL4: x64Prog_env_51 = write «x64_enc_arith_or_reg» x64_enc_arith_or_reg_v x64Prog_env_50 -/
def x64Prog_env_51 : sem_env v :=
  write (implode (lit "x64_enc_arith_or_reg")) x64_enc_arith_or_reg_v x64Prog_env_50

/- HOL4: x64_enc_arith_xor_reg_v =
  Closure (merge_env x64Prog_env_51 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [App (Arith Or (WordT W8))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 16w);
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                  (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)];
              App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 16w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                             Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
           Con (SOME (Short «::»))
             [Lit (Word8 49w);
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 112w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                  (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                    App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 112w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                          Lit (Word8 3w)]; Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]])) -/
def x64_enc_arith_xor_reg_v : v :=
  Closure (merge_env x64Prog_env_51 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [App (ast.Arith ast.Or (WordT W8))
            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                [App (ast.Arith ast.And (WordT W8))
                    [Lit (Word8 (n2w 16)),
                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [If
                                        (App (ast.Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Lit (IntLit (int_of_num 16))])
                                        (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 7))],
                          Lit (Word8 (n2w 4))]],
                  Lit (Word8 (n2w 4))],
              App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 16)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 7))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 2))],
                  Lit (Word8 (n2w 72))]],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 49)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 112)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [If
                                        (App (ast.Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Lit (IntLit (int_of_num 16))])
                                        (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
                                  Lit (Word8 (n2w 4))]],
                          Lit (Word8 (n2w 4))],
                      App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))]],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 192))]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]]))

/- HOL4: x64Prog_env_52 = write «x64_enc_arith_xor_reg» x64_enc_arith_xor_reg_v x64Prog_env_51 -/
def x64Prog_env_52 : sem_env v :=
  write (implode (lit "x64_enc_arith_xor_reg")) x64_enc_arith_xor_reg_v x64Prog_env_51

/- HOL4: x64_enc_fpless_v =
  Closure (merge_env x64Prog_env_52 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [Lit (Word8 102w);
              Con (SOME (Short «::»))
                [Lit (Word8 15w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 47w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (Arith (Mod RoundDown) IntT) [Var (Short «v3»); Lit (IntLit 8)]];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                                Lit (Word8 3w)]; Lit (Word8 192w)]];
                       App ListAppend
                         [App ListAppend
                            [App ListAppend
                               [If
                                  (App (Test Equal (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 112w);
                                         If
                                           (App (Test Equal (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «v1»); Lit (IntLit 16)])
                                                                (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                        Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 16w)])
                                           (Lit (Word8 16w)) (Lit (Word8 0w))]; Lit (Word8 0w)])
                                  (Con (SOME (Short «[]»)) [])
                                  (Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 7w);
                                            If
                                              (App (Test Equal (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 16w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [If
                                                                   (App (Test (Compare Lt) IntT)
                                                                      [Var (Short «v1»); Lit (IntLit 16)])
                                                                   (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                           Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 16w)])
                                              (Lit (Word8 1w)) (Lit (Word8 0w))]; Lit (Word8 64w)];
                                      Con (SOME (Short «[]»)) []]);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 112w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                                    (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                         Lit (Word8 4w)]; Lit (Word8 184w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 122w);
                                                  Con (SOME (Short «::»)) [Lit (Word8 4w); Con (SOME (Short «[]»)) []]]]]]]]];
                             If
                               (App Equality
                                  [If
                                     (App (Test Equal (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 16w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                                          (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                               Lit (Word8 4w)]]; Lit (Word8 0w)]) (Con (SOME (Short «[]»)) [])
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «v1»); Lit (IntLit 16)])
                                                                (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                        Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                                            Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]); Con (SOME (Short «[]»)) []])
                               (Con (SOME (Short «::»)) [Lit (Word8 64w); Con (SOME (Short «[]»)) []])
                               (If
                                  (App (Test Equal (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 16w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [If
                                                       (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                                       (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                               Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 0w)])
                                  (Con (SOME (Short «[]»)) [])
                                  (Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 16w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [If
                                                             (App (Test (Compare Lt) IntT)
                                                                [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                                             (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                                  Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 64w)];
                                      Con (SOME (Short «[]»)) []]))];
                          Con (SOME (Short «::»))
                            [Lit (Word8 15w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 146w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 112w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                                    (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                         Lit (Word8 4w)]; Lit (Word8 192w)]; Con (SOME (Short «[]»)) []]]]]]]]]))) -/
def x64_enc_fpless_v : v :=
  Closure (merge_env x64Prog_env_52 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 102)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 15)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 47)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (ast.Arith (ast.Mod RoundDown) IntT)
                                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 8))]],
                            App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word8 (n2w 5))],
                                        Lit (Word8 (n2w 5))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 192))]],
                        App ListAppend
                          [App ListAppend
                              [App ListAppend
                                  [If
                                      (App (ast.Test ast.Equal (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 112)),
                                              If
                                                (App (ast.Test ast.Equal (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [Lit (Word8 (n2w 16)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [If
                                                                          (App (ast.Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1"))),
                                                                              Lit (IntLit (int_of_num 16))])
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v1"))))
                                                                          (Lit (IntLit (int_of_num 0)))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Lit (Word8 (n2w 7))],
                                                            Lit (Word8 (n2w 4))]],
                                                    Lit (Word8 (n2w 16))])
                                                (Lit (Word8 (n2w 16))) (Lit (Word8 (n2w 0)))],
                                          Lit (Word8 (n2w 0))])
                                      (Con (some («namespace».Short (implode (lit "[]")))) [])
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 7)),
                                                  If
                                                    (App (ast.Test ast.Equal (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [Lit (Word8 (n2w 16)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [If
                                                                              (App (ast.Test (Compare Lt) IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1"))),
                                                                                  Lit (IntLit (int_of_num 16))])
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1"))))
                                                                              (Lit (IntLit (int_of_num 0)))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 7))],
                                                                Lit (Word8 (n2w 4))]],
                                                        Lit (Word8 (n2w 16))])
                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0)))],
                                              Lit (Word8 (n2w 64))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 112)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v1"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))]],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 184))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 122)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (Word8 (n2w 4)),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]]]],
                                If
                                  (App Equality
                                    [If
                                        (App (ast.Test ast.Equal (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [Lit (Word8 (n2w 16)),
                                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [If
                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Lit (IntLit (int_of_num 16))])
                                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                                  (Lit (IntLit (int_of_num 0)))],
                                                            Lit (Word8 (n2w 4))],
                                                        Lit (Word8 (n2w 7))],
                                                    Lit (Word8 (n2w 4))]],
                                            Lit (Word8 (n2w 0))])
                                        (Con (some («namespace».Short (implode (lit "[]")))) [])
                                        (Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith ast.Or (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [Lit (Word8 (n2w 16)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [If
                                                                          (App (ast.Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1"))),
                                                                              Lit (IntLit (int_of_num 16))])
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v1"))))
                                                                          (Lit (IntLit (int_of_num 0)))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Lit (Word8 (n2w 7))],
                                                            Lit (Word8 (n2w 4))]],
                                                    Lit (Word8 (n2w 4))],
                                                Lit (Word8 (n2w 64))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                                      Con (some («namespace».Short (implode (lit "[]")))) []])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 64)), Con (some («namespace».Short (implode (lit "[]")))) []])
                                  (If
                                    (App (ast.Test ast.Equal (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [Lit (Word8 (n2w 16)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v1"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 7))],
                                                Lit (Word8 (n2w 4))]],
                                        Lit (Word8 (n2w 0))])
                                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 16)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [If
                                                                      (App (ast.Test (Compare Lt) IntT)
                                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                                          Lit (IntLit (int_of_num 16))])
                                                                      (Ident («namespace».Short (implode (lit "v1"))))
                                                                      (Lit (IntLit (int_of_num 0)))],
                                                                Lit (Word8 (n2w 4))],
                                                            Lit (Word8 (n2w 7))],
                                                        Lit (Word8 (n2w 4))]],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 64))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 15)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 146)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 112)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v1"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))]],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 192))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])))

/- HOL4: x64Prog_env_53 = write «x64_enc_fpless» x64_enc_fpless_v x64Prog_env_52 -/
def x64Prog_env_53 : sem_env v := write (implode (lit "x64_enc_fpless")) x64_enc_fpless_v x64Prog_env_52

/- HOL4: x64_enc_fplessequal_v =
  Closure (merge_env x64Prog_env_53 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [Lit (Word8 102w);
              Con (SOME (Short «::»))
                [Lit (Word8 15w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 47w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (Arith (Mod RoundDown) IntT) [Var (Short «v3»); Lit (IntLit 8)]];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                                Lit (Word8 3w)]; Lit (Word8 192w)]];
                       App ListAppend
                         [App ListAppend
                            [App ListAppend
                               [If
                                  (App (Test Equal (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 112w);
                                         If
                                           (App (Test Equal (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «v1»); Lit (IntLit 16)])
                                                                (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                        Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 16w)])
                                           (Lit (Word8 16w)) (Lit (Word8 0w))]; Lit (Word8 0w)])
                                  (Con (SOME (Short «[]»)) [])
                                  (Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 7w);
                                            If
                                              (App (Test Equal (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 16w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [If
                                                                   (App (Test (Compare Lt) IntT)
                                                                      [Var (Short «v1»); Lit (IntLit 16)])
                                                                   (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                           Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 16w)])
                                              (Lit (Word8 1w)) (Lit (Word8 0w))]; Lit (Word8 64w)];
                                      Con (SOME (Short «[]»)) []]);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 112w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                                    (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                         Lit (Word8 4w)]; Lit (Word8 184w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 122w);
                                                  Con (SOME (Short «::»)) [Lit (Word8 4w); Con (SOME (Short «[]»)) []]]]]]]]];
                             If
                               (App Equality
                                  [If
                                     (App (Test Equal (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 16w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                                          (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                               Lit (Word8 4w)]]; Lit (Word8 0w)]) (Con (SOME (Short «[]»)) [])
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «v1»); Lit (IntLit 16)])
                                                                (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                        Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                                            Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]); Con (SOME (Short «[]»)) []])
                               (Con (SOME (Short «::»)) [Lit (Word8 64w); Con (SOME (Short «[]»)) []])
                               (If
                                  (App (Test Equal (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 16w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [If
                                                       (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                                       (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                               Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 0w)])
                                  (Con (SOME (Short «[]»)) [])
                                  (Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 16w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [If
                                                             (App (Test (Compare Lt) IntT)
                                                                [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                                             (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                                  Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 64w)];
                                      Con (SOME (Short «[]»)) []]))];
                          Con (SOME (Short «::»))
                            [Lit (Word8 15w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 150w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 112w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                                    (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                         Lit (Word8 4w)]; Lit (Word8 192w)]; Con (SOME (Short «[]»)) []]]]]]]]]))) -/
def x64_enc_fplessequal_v : v :=
  Closure (merge_env x64Prog_env_53 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 102)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 15)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 47)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (ast.Arith (ast.Mod RoundDown) IntT)
                                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 8))]],
                            App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word8 (n2w 5))],
                                        Lit (Word8 (n2w 5))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 192))]],
                        App ListAppend
                          [App ListAppend
                              [App ListAppend
                                  [If
                                      (App (ast.Test ast.Equal (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 112)),
                                              If
                                                (App (ast.Test ast.Equal (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [Lit (Word8 (n2w 16)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [If
                                                                          (App (ast.Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1"))),
                                                                              Lit (IntLit (int_of_num 16))])
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v1"))))
                                                                          (Lit (IntLit (int_of_num 0)))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Lit (Word8 (n2w 7))],
                                                            Lit (Word8 (n2w 4))]],
                                                    Lit (Word8 (n2w 16))])
                                                (Lit (Word8 (n2w 16))) (Lit (Word8 (n2w 0)))],
                                          Lit (Word8 (n2w 0))])
                                      (Con (some («namespace».Short (implode (lit "[]")))) [])
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 7)),
                                                  If
                                                    (App (ast.Test ast.Equal (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [Lit (Word8 (n2w 16)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [If
                                                                              (App (ast.Test (Compare Lt) IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1"))),
                                                                                  Lit (IntLit (int_of_num 16))])
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1"))))
                                                                              (Lit (IntLit (int_of_num 0)))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 7))],
                                                                Lit (Word8 (n2w 4))]],
                                                        Lit (Word8 (n2w 16))])
                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0)))],
                                              Lit (Word8 (n2w 64))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 112)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v1"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))]],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 184))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 122)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (Word8 (n2w 4)),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]]]],
                                If
                                  (App Equality
                                    [If
                                        (App (ast.Test ast.Equal (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [Lit (Word8 (n2w 16)),
                                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [If
                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Lit (IntLit (int_of_num 16))])
                                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                                  (Lit (IntLit (int_of_num 0)))],
                                                            Lit (Word8 (n2w 4))],
                                                        Lit (Word8 (n2w 7))],
                                                    Lit (Word8 (n2w 4))]],
                                            Lit (Word8 (n2w 0))])
                                        (Con (some («namespace».Short (implode (lit "[]")))) [])
                                        (Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith ast.Or (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [Lit (Word8 (n2w 16)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [If
                                                                          (App (ast.Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1"))),
                                                                              Lit (IntLit (int_of_num 16))])
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v1"))))
                                                                          (Lit (IntLit (int_of_num 0)))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Lit (Word8 (n2w 7))],
                                                            Lit (Word8 (n2w 4))]],
                                                    Lit (Word8 (n2w 4))],
                                                Lit (Word8 (n2w 64))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                                      Con (some («namespace».Short (implode (lit "[]")))) []])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 64)), Con (some («namespace».Short (implode (lit "[]")))) []])
                                  (If
                                    (App (ast.Test ast.Equal (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [Lit (Word8 (n2w 16)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v1"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 7))],
                                                Lit (Word8 (n2w 4))]],
                                        Lit (Word8 (n2w 0))])
                                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 16)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [If
                                                                      (App (ast.Test (Compare Lt) IntT)
                                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                                          Lit (IntLit (int_of_num 16))])
                                                                      (Ident («namespace».Short (implode (lit "v1"))))
                                                                      (Lit (IntLit (int_of_num 0)))],
                                                                Lit (Word8 (n2w 4))],
                                                            Lit (Word8 (n2w 7))],
                                                        Lit (Word8 (n2w 4))]],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 64))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 15)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 150)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 112)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v1"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))]],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 192))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])))

/- HOL4: x64Prog_env_54 = write «x64_enc_fplessequal» x64_enc_fplessequal_v x64Prog_env_53 -/
def x64Prog_env_54 : sem_env v :=
  write (implode (lit "x64_enc_fplessequal")) x64_enc_fplessequal_v x64Prog_env_53

/- HOL4: x64_enc_fpequal_v =
  Closure (merge_env x64Prog_env_54 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [Lit (Word8 102w);
              Con (SOME (Short «::»))
                [Lit (Word8 15w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 47w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (Arith (Mod RoundDown) IntT) [Var (Short «v3»); Lit (IntLit 8)]];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                                Lit (Word8 3w)]; Lit (Word8 192w)]];
                       App ListAppend
                         [App ListAppend
                            [App ListAppend
                               [If
                                  (App (Test Equal (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 112w);
                                         If
                                           (App (Test Equal (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «v1»); Lit (IntLit 16)])
                                                                (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                        Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 16w)])
                                           (Lit (Word8 16w)) (Lit (Word8 0w))]; Lit (Word8 0w)])
                                  (Con (SOME (Short «[]»)) [])
                                  (Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 7w);
                                            If
                                              (App (Test Equal (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 16w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [If
                                                                   (App (Test (Compare Lt) IntT)
                                                                      [Var (Short «v1»); Lit (IntLit 16)])
                                                                   (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                           Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 16w)])
                                              (Lit (Word8 1w)) (Lit (Word8 0w))]; Lit (Word8 64w)];
                                      Con (SOME (Short «[]»)) []]);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 112w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                                    (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                         Lit (Word8 4w)]; Lit (Word8 184w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 122w);
                                                  Con (SOME (Short «::»)) [Lit (Word8 4w); Con (SOME (Short «[]»)) []]]]]]]]];
                             If
                               (App Equality
                                  [If
                                     (App (Test Equal (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 16w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                                          (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                               Lit (Word8 4w)]]; Lit (Word8 0w)]) (Con (SOME (Short «[]»)) [])
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «v1»); Lit (IntLit 16)])
                                                                (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                        Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                                            Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]); Con (SOME (Short «[]»)) []])
                               (Con (SOME (Short «::»)) [Lit (Word8 64w); Con (SOME (Short «[]»)) []])
                               (If
                                  (App (Test Equal (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 16w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [If
                                                       (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                                       (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                               Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 0w)])
                                  (Con (SOME (Short «[]»)) [])
                                  (Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 16w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [If
                                                             (App (Test (Compare Lt) IntT)
                                                                [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                                                             (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                                  Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 64w)];
                                      Con (SOME (Short «[]»)) []]))];
                          Con (SOME (Short «::»))
                            [Lit (Word8 15w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 148w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 112w);
                                            App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                                    (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                         Lit (Word8 4w)]; Lit (Word8 192w)]; Con (SOME (Short «[]»)) []]]]]]]]]))) -/
def x64_enc_fpequal_v : v :=
  Closure (merge_env x64Prog_env_54 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 102)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 15)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 47)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (ast.Arith (ast.Mod RoundDown) IntT)
                                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 8))]],
                            App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word8 (n2w 5))],
                                        Lit (Word8 (n2w 5))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 192))]],
                        App ListAppend
                          [App ListAppend
                              [App ListAppend
                                  [If
                                      (App (ast.Test ast.Equal (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 112)),
                                              If
                                                (App (ast.Test ast.Equal (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [Lit (Word8 (n2w 16)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [If
                                                                          (App (ast.Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1"))),
                                                                              Lit (IntLit (int_of_num 16))])
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v1"))))
                                                                          (Lit (IntLit (int_of_num 0)))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Lit (Word8 (n2w 7))],
                                                            Lit (Word8 (n2w 4))]],
                                                    Lit (Word8 (n2w 16))])
                                                (Lit (Word8 (n2w 16))) (Lit (Word8 (n2w 0)))],
                                          Lit (Word8 (n2w 0))])
                                      (Con (some («namespace».Short (implode (lit "[]")))) [])
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 7)),
                                                  If
                                                    (App (ast.Test ast.Equal (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [Lit (Word8 (n2w 16)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [If
                                                                              (App (ast.Test (Compare Lt) IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1"))),
                                                                                  Lit (IntLit (int_of_num 16))])
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1"))))
                                                                              (Lit (IntLit (int_of_num 0)))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 7))],
                                                                Lit (Word8 (n2w 4))]],
                                                        Lit (Word8 (n2w 16))])
                                                    (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0)))],
                                              Lit (Word8 (n2w 64))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 112)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v1"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))]],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 184))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 122)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (Word8 (n2w 4)),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]]]],
                                If
                                  (App Equality
                                    [If
                                        (App (ast.Test ast.Equal (WordT W8))
                                          [App (ast.Arith ast.And (WordT W8))
                                              [Lit (Word8 (n2w 16)),
                                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [If
                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Lit (IntLit (int_of_num 16))])
                                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                                  (Lit (IntLit (int_of_num 0)))],
                                                            Lit (Word8 (n2w 4))],
                                                        Lit (Word8 (n2w 7))],
                                                    Lit (Word8 (n2w 4))]],
                                            Lit (Word8 (n2w 0))])
                                        (Con (some («namespace».Short (implode (lit "[]")))) [])
                                        (Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith ast.Or (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [Lit (Word8 (n2w 16)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [If
                                                                          (App (ast.Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1"))),
                                                                              Lit (IntLit (int_of_num 16))])
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v1"))))
                                                                          (Lit (IntLit (int_of_num 0)))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Lit (Word8 (n2w 7))],
                                                            Lit (Word8 (n2w 4))]],
                                                    Lit (Word8 (n2w 4))],
                                                Lit (Word8 (n2w 64))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                                      Con (some («namespace».Short (implode (lit "[]")))) []])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 64)), Con (some («namespace».Short (implode (lit "[]")))) []])
                                  (If
                                    (App (ast.Test ast.Equal (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [Lit (Word8 (n2w 16)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v1"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 7))],
                                                Lit (Word8 (n2w 4))]],
                                        Lit (Word8 (n2w 0))])
                                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 16)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [If
                                                                      (App (ast.Test (Compare Lt) IntT)
                                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                                          Lit (IntLit (int_of_num 16))])
                                                                      (Ident («namespace».Short (implode (lit "v1"))))
                                                                      (Lit (IntLit (int_of_num 0)))],
                                                                Lit (Word8 (n2w 4))],
                                                            Lit (Word8 (n2w 7))],
                                                        Lit (Word8 (n2w 4))]],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 64))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 15)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 148)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 112)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v1"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))]],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 192))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])))

/- HOL4: x64Prog_env_55 = write «x64_enc_fpequal» x64_enc_fpequal_v x64Prog_env_54 -/
def x64Prog_env_55 : sem_env v := write (implode (lit "x64_enc_fpequal")) x64_enc_fpequal_v x64Prog_env_54

/- HOL4: x64_enc_fpabs_v =
  Closure (merge_env x64Prog_env_55 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 102w);
           Con (SOME (Short «::»))
             [Lit (Word8 15w);
              Con (SOME (Short «::»))
                [Lit (Word8 56w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 41w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                                Lit (Word8 3w)]; Lit (Word8 192w)]];
                       Con (SOME (Short «::»))
                         [Lit (Word8 102w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 15w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 115w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                                      Lit (Word8 208w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 1w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 102w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 15w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 84w);
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (Arith (Mod RoundDown) IntT)
                                                          [Var (Short «v2»); Lit (IntLit 8)]];
                                                     App (Arith Or (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 5w)]; Lit (Word8 5w)]; Lit (Word8 3w)];
                                                        Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]]]])) -/
def x64_enc_fpabs_v : v :=
  Closure (merge_env x64Prog_env_55 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 102)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 56)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 41)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (ast.Arith (ast.Mod RoundDown) IntT)
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 8))]],
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 192))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 102)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 15)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 115)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 8))]],
                                              Lit (Word8 (n2w 208))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 1)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 102)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 15)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 84)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.Or (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                                          Lit (IntLit (int_of_num 8))]],
                                                                  App (ast.Arith ast.Or (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit (Word8 (n2w 5))],
                                                                              Lit (Word8 (n2w 5))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 192))]],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]]]]]]]]]))

/- HOL4: x64Prog_env_56 = write «x64_enc_fpabs» x64_enc_fpabs_v x64Prog_env_55 -/
def x64Prog_env_56 : sem_env v := write (implode (lit "x64_enc_fpabs")) x64_enc_fpabs_v x64Prog_env_55

/- HOL4: x64_enc_fpneg_v =
  Closure (merge_env x64Prog_env_56 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 102w);
           Con (SOME (Short «::»))
             [Lit (Word8 15w);
              Con (SOME (Short «::»))
                [Lit (Word8 56w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 41w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                                Lit (Word8 3w)]; Lit (Word8 192w)]];
                       Con (SOME (Short «::»))
                         [Lit (Word8 102w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 15w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 115w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                                      Lit (Word8 240w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 63w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 102w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 15w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 87w);
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (Arith (Mod RoundDown) IntT)
                                                          [Var (Short «v2»); Lit (IntLit 8)]];
                                                     App (Arith Or (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                 Lit (Word8 5w)]; Lit (Word8 5w)]; Lit (Word8 3w)];
                                                        Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]]]])) -/
def x64_enc_fpneg_v : v :=
  Closure (merge_env x64Prog_env_56 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 102)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 56)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 41)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (ast.Arith (ast.Mod RoundDown) IntT)
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 8))]],
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 192))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 102)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 15)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 115)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 8))]],
                                              Lit (Word8 (n2w 240))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 63)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 102)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 15)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 87)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.Or (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                                          Lit (IntLit (int_of_num 8))]],
                                                                  App (ast.Arith ast.Or (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit (Word8 (n2w 5))],
                                                                              Lit (Word8 (n2w 5))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 192))]],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]]]]]]]]]))

/- HOL4: x64Prog_env_57 = write «x64_enc_fpneg» x64_enc_fpneg_v x64Prog_env_56 -/
def x64Prog_env_57 : sem_env v := write (implode (lit "x64_enc_fpneg")) x64_enc_fpneg_v x64Prog_env_56

/- HOL4: x64_enc_fpsqrt_v =
  Closure (merge_env x64Prog_env_57 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 242w);
           Con (SOME (Short «::»))
             [Lit (Word8 15w);
              Con (SOME (Short «::»))
                [Lit (Word8 81w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 8)]];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 102w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 15w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 47w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                                   App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)];
                                            Lit (Word8 5w)]; Lit (Word8 3w)]; Lit (Word8 192w)]];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 139w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 5w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 102w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 15w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 56w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 41w);
                                                              Con (SOME (Short «::»))
                                                                [App (Arith Or (WordT W8))
                                                                   [App (FromTo IntT (WordT W8))
                                                                      [App (Arith (Mod RoundDown) IntT)
                                                                         [Var (Short «v1»); Lit (IntLit 8)]];
                                                                    App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v1»)]; Lit (Word8 5w)];
                                                                             Lit (Word8 5w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])) -/
def x64_enc_fpsqrt_v : v :=
  Closure (merge_env x64Prog_env_57 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 242)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 81)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))]],
                          App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 5))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 192))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 102)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 15)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 47)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 8))]],
                                          App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word8 (n2w 5))],
                                                      Lit (Word8 (n2w 5))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 192))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 15)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 139)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 5)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 0)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 0)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 102)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 15)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 56)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 41)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith
                                                                                              (ast.Mod RoundDown) IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v1"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 8))]],
                                                                                      App (ast.Arith ast.Or (WordT W8))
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
                                                                                                          (n2w 5))],
                                                                                                  Lit (Word8 (n2w 5))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 192))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]]]]]]]]]]]]]]]]]))

/- HOL4: x64Prog_env_58 = write «x64_enc_fpsqrt» x64_enc_fpsqrt_v x64Prog_env_57 -/
def x64Prog_env_58 : sem_env v := write (implode (lit "x64_enc_fpsqrt")) x64_enc_fpsqrt_v x64Prog_env_57

/- HOL4: x64_enc_fpadd_v =
  Closure (merge_env x64Prog_env_58 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 242w);
           Con (SOME (Short «::»))
             [Lit (Word8 15w);
              Con (SOME (Short «::»))
                [Lit (Word8 88w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 8)]];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 102w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 15w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 47w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                                   App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)];
                                            Lit (Word8 5w)]; Lit (Word8 3w)]; Lit (Word8 192w)]];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 139w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 5w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 102w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 15w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 56w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 41w);
                                                              Con (SOME (Short «::»))
                                                                [App (Arith Or (WordT W8))
                                                                   [App (FromTo IntT (WordT W8))
                                                                      [App (Arith (Mod RoundDown) IntT)
                                                                         [Var (Short «v1»); Lit (IntLit 8)]];
                                                                    App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v1»)]; Lit (Word8 5w)];
                                                                             Lit (Word8 5w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])) -/
def x64_enc_fpadd_v : v :=
  Closure (merge_env x64Prog_env_58 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 242)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 88)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))]],
                          App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 5))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 192))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 102)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 15)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 47)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 8))]],
                                          App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word8 (n2w 5))],
                                                      Lit (Word8 (n2w 5))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 192))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 15)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 139)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 5)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 0)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 0)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 102)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 15)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 56)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 41)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith
                                                                                              (ast.Mod RoundDown) IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v1"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 8))]],
                                                                                      App (ast.Arith ast.Or (WordT W8))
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
                                                                                                          (n2w 5))],
                                                                                                  Lit (Word8 (n2w 5))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 192))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]]]]]]]]]]]]]]]]]))

/- HOL4: x64Prog_env_59 = write «x64_enc_fpadd» x64_enc_fpadd_v x64Prog_env_58 -/
def x64Prog_env_59 : sem_env v := write (implode (lit "x64_enc_fpadd")) x64_enc_fpadd_v x64Prog_env_58

/- HOL4: x64_enc_fpsub_v =
  Closure (merge_env x64Prog_env_59 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 242w);
           Con (SOME (Short «::»))
             [Lit (Word8 15w);
              Con (SOME (Short «::»))
                [Lit (Word8 92w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 8)]];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 102w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 15w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 47w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                                   App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)];
                                            Lit (Word8 5w)]; Lit (Word8 3w)]; Lit (Word8 192w)]];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 139w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 5w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 102w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 15w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 56w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 41w);
                                                              Con (SOME (Short «::»))
                                                                [App (Arith Or (WordT W8))
                                                                   [App (FromTo IntT (WordT W8))
                                                                      [App (Arith (Mod RoundDown) IntT)
                                                                         [Var (Short «v1»); Lit (IntLit 8)]];
                                                                    App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v1»)]; Lit (Word8 5w)];
                                                                             Lit (Word8 5w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])) -/
def x64_enc_fpsub_v : v :=
  Closure (merge_env x64Prog_env_59 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 242)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 92)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))]],
                          App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 5))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 192))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 102)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 15)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 47)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 8))]],
                                          App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word8 (n2w 5))],
                                                      Lit (Word8 (n2w 5))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 192))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 15)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 139)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 5)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 0)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 0)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 102)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 15)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 56)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 41)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith
                                                                                              (ast.Mod RoundDown) IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v1"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 8))]],
                                                                                      App (ast.Arith ast.Or (WordT W8))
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
                                                                                                          (n2w 5))],
                                                                                                  Lit (Word8 (n2w 5))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 192))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]]]]]]]]]]]]]]]]]))

/- HOL4: x64Prog_env_60 = write «x64_enc_fpsub» x64_enc_fpsub_v x64Prog_env_59 -/
def x64Prog_env_60 : sem_env v := write (implode (lit "x64_enc_fpsub")) x64_enc_fpsub_v x64Prog_env_59

/- HOL4: x64_enc_fpmul_v =
  Closure (merge_env x64Prog_env_60 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 242w);
           Con (SOME (Short «::»))
             [Lit (Word8 15w);
              Con (SOME (Short «::»))
                [Lit (Word8 89w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 8)]];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 102w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 15w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 47w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                                   App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)];
                                            Lit (Word8 5w)]; Lit (Word8 3w)]; Lit (Word8 192w)]];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 139w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 5w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 102w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 15w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 56w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 41w);
                                                              Con (SOME (Short «::»))
                                                                [App (Arith Or (WordT W8))
                                                                   [App (FromTo IntT (WordT W8))
                                                                      [App (Arith (Mod RoundDown) IntT)
                                                                         [Var (Short «v1»); Lit (IntLit 8)]];
                                                                    App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v1»)]; Lit (Word8 5w)];
                                                                             Lit (Word8 5w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])) -/
def x64_enc_fpmul_v : v :=
  Closure (merge_env x64Prog_env_60 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 242)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 89)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))]],
                          App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 5))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 192))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 102)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 15)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 47)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 8))]],
                                          App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word8 (n2w 5))],
                                                      Lit (Word8 (n2w 5))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 192))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 15)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 139)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 5)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 0)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 0)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 102)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 15)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 56)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 41)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith
                                                                                              (ast.Mod RoundDown) IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v1"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 8))]],
                                                                                      App (ast.Arith ast.Or (WordT W8))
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
                                                                                                          (n2w 5))],
                                                                                                  Lit (Word8 (n2w 5))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 192))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]]]]]]]]]]]]]]]]]))

/- HOL4: x64Prog_env_61 = write «x64_enc_fpmul» x64_enc_fpmul_v x64Prog_env_60 -/
def x64Prog_env_61 : sem_env v := write (implode (lit "x64_enc_fpmul")) x64_enc_fpmul_v x64Prog_env_60

/- HOL4: x64_enc_fpdiv_v =
  Closure (merge_env x64Prog_env_61 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 242w);
           Con (SOME (Short «::»))
             [Lit (Word8 15w);
              Con (SOME (Short «::»))
                [Lit (Word8 94w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 8)]];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 102w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 15w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 47w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                                   App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)];
                                            Lit (Word8 5w)]; Lit (Word8 3w)]; Lit (Word8 192w)]];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 15w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 139w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 5w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 0w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 0w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 102w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 15w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 56w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 41w);
                                                              Con (SOME (Short «::»))
                                                                [App (Arith Or (WordT W8))
                                                                   [App (FromTo IntT (WordT W8))
                                                                      [App (Arith (Mod RoundDown) IntT)
                                                                         [Var (Short «v1»); Lit (IntLit 8)]];
                                                                    App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v1»)]; Lit (Word8 5w)];
                                                                             Lit (Word8 5w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]])) -/
def x64_enc_fpdiv_v : v :=
  Closure (merge_env x64Prog_env_61 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 242)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 94)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))]],
                          App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 5))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 192))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 102)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 15)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 47)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 8))]],
                                          App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
                                                          Lit (Word8 (n2w 5))],
                                                      Lit (Word8 (n2w 5))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 192))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 15)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 139)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 5)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 0)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 0)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 102)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 15)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 56)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 41)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [App
                                                                                            (ast.Arith
                                                                                              (ast.Mod RoundDown) IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v1"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 8))]],
                                                                                      App (ast.Arith ast.Or (WordT W8))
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
                                                                                                          (n2w 5))],
                                                                                                  Lit (Word8 (n2w 5))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 192))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]]]]]]]]]]]]]]]]]))

/- HOL4: x64Prog_env_62 = write «x64_enc_fpdiv» x64_enc_fpdiv_v x64Prog_env_61 -/
def x64Prog_env_62 : sem_env v := write (implode (lit "x64_enc_fpdiv")) x64_enc_fpdiv_v x64Prog_env_61

/- HOL4: x64_enc_fpmov_v =
  Closure (merge_env x64Prog_env_62 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 242w);
           Con (SOME (Short «::»))
             [Lit (Word8 15w);
              Con (SOME (Short «::»))
                [Lit (Word8 16w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 8)]];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]])) -/
def x64_enc_fpmov_v : v :=
  Closure (merge_env x64Prog_env_62 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 242)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 16)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))]],
                          App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 5))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 192))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: x64Prog_env_63 = write «x64_enc_fpmov» x64_enc_fpmov_v x64Prog_env_62 -/
def x64Prog_env_63 : sem_env v := write (implode (lit "x64_enc_fpmov")) x64_enc_fpmov_v x64Prog_env_62

/- HOL4: x64_enc_fpmovtoreg_v =
  Closure (merge_env x64Prog_env_63 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 102w);
           App ListAppend
             [If
                (App (Test Equal (WordT W8))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 16w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                        (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                             Lit (Word8 4w)]]; Lit (Word8 128w)]; Lit (Word8 0w)]) (Con (SOME (Short «[]»)) [])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)]; Con (SOME (Short «[]»)) []]);
              Con (SOME (Short «::»))
                [Lit (Word8 15w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 126w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 112w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                        (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                                Lit (Word8 3w)]; Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]]])) -/
def x64_enc_fpmovtoreg_v : v :=
  Closure (merge_env x64Prog_env_63 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 102)),
          App ListAppend
            [If
                (App (ast.Test ast.Equal (WordT W8))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [If
                                              (App (ast.Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 16))])
                                              (Ident («namespace».Short (implode (lit "v1"))))
                                              (Lit (IntLit (int_of_num 0)))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 128))],
                    Lit (Word8 (n2w 0))])
                (Con (some («namespace».Short (implode (lit "[]")))) [])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 16)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [If
                                                  (App (ast.Test (Compare Lt) IntT)
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 16))])
                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                  (Lit (IntLit (int_of_num 0)))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 72))],
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 15)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 126)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v1"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))]],
                                  Lit (Word8 (n2w 4))],
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 192))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))

/- HOL4: x64Prog_env_64 = write «x64_enc_fpmovtoreg» x64_enc_fpmovtoreg_v x64Prog_env_63 -/
def x64Prog_env_64 : sem_env v :=
  write (implode (lit "x64_enc_fpmovtoreg")) x64_enc_fpmovtoreg_v x64Prog_env_63

/- HOL4: x64_enc_fpmovfromreg_v =
  Closure (merge_env x64Prog_env_64 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 102w);
           App ListAppend
             [If
                (App (Test Equal (WordT W8))
                   [App (Arith Or (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 16w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                             Lit (Word8 4w)]]; Lit (Word8 128w)]; Lit (Word8 0w)]) (Con (SOME (Short «[]»)) [])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                           (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)]; Con (SOME (Short «[]»)) []]);
              Con (SOME (Short «::»))
                [Lit (Word8 15w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 110w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 112w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                                        (Var (Short «v2»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                          App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                                Lit (Word8 3w)]; Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]]])) -/
def x64_enc_fpmovfromreg_v : v :=
  Closure (merge_env x64Prog_env_64 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 102)),
          App ListAppend
            [If
                (App (ast.Test ast.Equal (WordT W8))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 16)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [If
                                              (App (ast.Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                  Lit (IntLit (int_of_num 16))])
                                              (Ident («namespace».Short (implode (lit "v2"))))
                                              (Lit (IntLit (int_of_num 0)))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 128))],
                    Lit (Word8 (n2w 0))])
                (Con (some («namespace».Short (implode (lit "[]")))) [])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 16)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [If
                                                  (App (ast.Test (Compare Lt) IntT)
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (IntLit (int_of_num 16))])
                                                  (Ident («namespace».Short (implode (lit "v2"))))
                                                  (Lit (IntLit (int_of_num 0)))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 72))],
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 15)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 110)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 112)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [If
                                                (App (ast.Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (IntLit (int_of_num 16))])
                                                (Ident («namespace».Short (implode (lit "v2"))))
                                                (Lit (IntLit (int_of_num 0)))],
                                          Lit (Word8 (n2w 4))]],
                                  Lit (Word8 (n2w 4))],
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word8 (n2w 5))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 192))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))

/- HOL4: x64Prog_env_65 = write «x64_enc_fpmovfromreg» x64_enc_fpmovfromreg_v x64Prog_env_64 -/
def x64Prog_env_65 : sem_env v :=
  write (implode (lit "x64_enc_fpmovfromreg")) x64_enc_fpmovfromreg_v x64Prog_env_64

/- HOL4: x64_enc_fptoint_v =
  Closure (merge_env x64Prog_env_65 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 242w);
           Con (SOME (Short «::»))
             [Lit (Word8 15w);
              Con (SOME (Short «::»))
                [Lit (Word8 230w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 8)]];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 102w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 15w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 115w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                                   Lit (Word8 248w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 12w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 102w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 15w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 115w);
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 8)]];
                                                  Lit (Word8 216w)];
                                               Con (SOME (Short «::»)) [Lit (Word8 12w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]])) -/
def x64_enc_fptoint_v : v :=
  Closure (merge_env x64Prog_env_65 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 242)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 230)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))]],
                          App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 5))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 192))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 102)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 15)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 115)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 8))]],
                                          Lit (Word8 (n2w 248))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 12)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 102)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 15)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 115)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App (ast.Arith ast.Or (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [App (ast.Arith (ast.Mod RoundDown) IntT)
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Lit (IntLit (int_of_num 8))]],
                                                              Lit (Word8 (n2w 216))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 12)),
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]]]]]]]]]))

/- HOL4: x64Prog_env_66 = write «x64_enc_fptoint» x64_enc_fptoint_v x64Prog_env_65 -/
def x64Prog_env_66 : sem_env v := write (implode (lit "x64_enc_fptoint")) x64_enc_fptoint_v x64Prog_env_65

/- HOL4: x64_enc_fpfromint_v =
  Closure (merge_env x64Prog_env_66 (merge_env mipsProg_env_70 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (Word8 243w);
           Con (SOME (Short «::»))
             [Lit (Word8 15w);
              Con (SOME (Short «::»))
                [Lit (Word8 230w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 8)]];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 5w)]; Lit (Word8 5w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]]])) -/
def x64_enc_fpfromint_v : v :=
  Closure (merge_env x64Prog_env_66 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 243)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 230)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (ast.Arith (ast.Mod RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))]],
                          App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (Word8 (n2w 5))],
                                      Lit (Word8 (n2w 5))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 192))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: x64Prog_env_67 = write «x64_enc_fpfromint» x64_enc_fpfromint_v x64Prog_env_66 -/
def x64Prog_env_67 : sem_env v := write (implode (lit "x64_enc_fpfromint")) x64_enc_fpfromint_v x64Prog_env_66

/- HOL4: x64Prog_env_68 =
  write_cons «Z8» (1,TypeStamp «Z8» 74 3)
    (write_cons «Z64» (0,TypeStamp «Z64» 74 2)
       (write_cons «Z32» (0,TypeStamp «Z32» 74 1) (write_cons «Z16» (0,TypeStamp «Z16» 74 0) x64Prog_env_67))) -/
def x64Prog_env_68 : sem_env v :=
  write_cons (implode (lit "Z8")) (1, TypeStamp (implode (lit "Z8")) 74 3)
    (write_cons (implode (lit "Z64")) (0, TypeStamp (implode (lit "Z64")) 74 2)
      (write_cons (implode (lit "Z32")) (0, TypeStamp (implode (lit "Z32")) 74 1)
        (write_cons (implode (lit "Z16")) (0, TypeStamp (implode (lit "Z16")) 74 0) x64Prog_env_67)))

/- HOL4: x64_enc_v =
  Closure (merge_env x64Prog_env_68 (merge_env mipsProg_env_70 init_env)) «v113»
    (Mat (Var (Short «v113»))
       [(Pcon (SOME (Short «Inst»)) [Pvar «v101»],
         Mat (Var (Short «v101»))
           [(Pcon (SOME (Short «Skip»)) [],Var (Short «x64_enc_skip»));
            (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
             App Opapp [App Opapp [Var (Short «x64_enc_const»); Var (Short «v2»)]; Var (Short «v1»)]);
            (Pcon (SOME (Short «Arith»)) [Pvar «v52»],
             Mat (Var (Short «v52»))
               [(Pcon (SOME (Short «Binop»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
                 Mat (Var (Short «v5»))
                   [(Pcon (SOME (Short «Reg_1»)) [Pvar «v3»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «Add»)) [],
                         App Opapp [App Opapp [Var (Short «x64_enc_arith_add_reg»); Var (Short «v7»)]; Var (Short «v3»)]);
                        (Pcon (SOME (Short «Sub»)) [],
                         App Opapp [App Opapp [Var (Short «x64_enc_arith_sub_reg»); Var (Short «v7»)]; Var (Short «v3»)]);
                        (Pcon (SOME (Short «And»)) [],
                         App Opapp [App Opapp [Var (Short «x64_enc_arith_and_reg»); Var (Short «v7»)]; Var (Short «v3»)]);
                        (Pcon (SOME (Short «Or»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «x64_enc_arith_or_reg»); Var (Short «v7»)]; Var (Short «v6»)];
                            Var (Short «v3»)]);
                        (Pcon (SOME (Short «Xor»)) [],
                         App Opapp [App Opapp [Var (Short «x64_enc_arith_xor_reg»); Var (Short «v7»)]; Var (Short «v3»)])]);
                    (Pcon (SOME (Short «Imm_1»)) [Pvar «v4»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «Add»)) [],
                         App Opapp [App Opapp [Var (Short «x64_enc_arith_add_imm»); Var (Short «v7»)]; Var (Short «v4»)]);
                        (Pcon (SOME (Short «Sub»)) [],
                         App Opapp [App Opapp [Var (Short «x64_enc_arith_sub_imm»); Var (Short «v7»)]; Var (Short «v4»)]);
                        (Pcon (SOME (Short «And»)) [],
                         App Opapp [App Opapp [Var (Short «x64_enc_arith_and_imm»); Var (Short «v7»)]; Var (Short «v4»)]);
                        (Pcon (SOME (Short «Or»)) [],
                         App Opapp [App Opapp [Var (Short «x64_enc_arith_or_imm»); Var (Short «v7»)]; Var (Short «v4»)]);
                        (Pcon (SOME (Short «Xor»)) [],
                         App Opapp [App Opapp [Var (Short «x64_enc_arith_xor_imm»); Var (Short «v7»)]; Var (Short «v4»)])])]);
                (Pcon (SOME (Short «Shift_1»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «Reg_1»)) [Pvar «v9»],
                     Mat (Var (Short «v14»))
                       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                         App Opapp
                           [App Opapp [Var (Short «x64_enc_arith_lsl_reg»); Var (Short «v13»)]; Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                         App Opapp
                           [App Opapp [Var (Short «x64_enc_arith_lsr_reg»); Var (Short «v13»)]; Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                         App Opapp
                           [App Opapp [Var (Short «x64_enc_arith_asr_reg»); Var (Short «v13»)]; Var (Short «v9»)]);
                        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                         App Opapp
                           [App Opapp [Var (Short «x64_enc_arith_ror_reg»); Var (Short «v13»)]; Var (Short «v9»)])]);
                    (Pcon (SOME (Short «Imm_1»)) [Pvar «v10»],
                     Mat (Var (Short «v14»))
                       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                         App Opapp
                           [App Opapp [Var (Short «x64_enc_arith_lsl_imm»); Var (Short «v13»)]; Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                         App Opapp
                           [App Opapp [Var (Short «x64_enc_arith_lsr_imm»); Var (Short «v13»)]; Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                         App Opapp
                           [App Opapp [Var (Short «x64_enc_arith_asr_imm»); Var (Short «v13»)]; Var (Short «v10»)]);
                        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                         App Opapp
                           [App Opapp [Var (Short «x64_enc_arith_ror_imm»); Var (Short «v13»)]; Var (Short «v10»)])])]);
                (Pcon (SOME (Short «Div_1»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                 Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                (Pcon (SOME (Short «Longmul»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                 App Opapp [Var (Short «x64_enc_arith_longmul»); Var (Short «v18»)]);
                (Pcon (SOME (Short «Longdiv»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                 App Opapp [Var (Short «x64_enc_arith_longdiv»); Var (Short «v22»)]);
                (Pcon (SOME (Short «Addcarry»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «x64_enc_arith_addcarry»); Var (Short «v30»)]; Var (Short «v28»)];
                    Var (Short «v27»)]);
                (Pcon (SOME (Short «Addoverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_arith_addoverflow»); Var (Short «v34»)]; Var (Short «v32»)];
                    Var (Short «v31»)]);
                (Pcon (SOME (Short «Suboverflow»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_arith_suboverflow»); Var (Short «v38»)]; Var (Short «v36»)];
                    Var (Short «v35»)]);
                (Pcon (SOME (Short «Imul»)) [Pvar «v47»; Pvar «v46»; Pvar «v45»; Pvar «v44»],
                 Let (SOME «v43»)
                   (App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith Or (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 64w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [If (App (Test (Compare Lt) IntT) [Var (Short «v44»); Lit (IntLit 16)])
                                              (Var (Short «v44»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                   Lit (Word8 4w)]; Lit (Word8 2w)]];
                          App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v44»); Lit (IntLit 16)])
                                           (Var (Short «v44»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]]; Lit (Word8 4w)])
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith Or (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 64w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [If (App (Test (Compare Lt) IntT) [Var (Short «v47»); Lit (IntLit 16)])
                                                    (Var (Short «v47»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                            Lit (Word8 7w)]; Lit (Word8 4w)]; Lit (Word8 2w)]];
                                App (Arith And (WordT W8))
                                  [Lit (Word8 16w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [If (App (Test (Compare Lt) IntT) [Var (Short «v45»); Lit (IntLit 16)])
                                                 (Var (Short «v45»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                      Lit (Word8 4w)]]]; Lit (Word8 4w)]; Lit (Word8 72w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 15w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 175w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 112w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [If (App (Test (Compare Lt) IntT) [Var (Short «v45»); Lit (IntLit 16)])
                                                 (Var (Short «v45»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                      Lit (Word8 4w)];
                                   App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 112w);
                                               App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [If
                                                       (App (Test (Compare Lt) IntT)
                                                          [Var (Short «v47»); Lit (IntLit 16)]) (Var (Short «v47»))
                                                       (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                                         Lit (Word8 3w)]; Lit (Word8 192w)]];
                                App ListAppend
                                  [App ListAppend
                                     [If
                                        (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 4); Var (Short «v44»)])
                                           (App Equality
                                              [If
                                                 (App (Test Equal (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 16w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                   [If
                                                                      (App (Test (Compare Lt) IntT)
                                                                         [Var (Short «v44»); Lit (IntLit 16)])
                                                                      (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                 Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]];
                                                     Lit (Word8 0w)]) (Con (SOME (Short «[]»)) [])
                                                 (Con (SOME (Short «::»))
                                                    [App (Arith Or (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [Lit (Word8 16w);
                                                              App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                         [If
                                                                            (App (Test (Compare Lt) IntT)
                                                                               [Var (Short «v44»); Lit (IntLit 16)])
                                                                            (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                       Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]];
                                                           Lit (Word8 4w)]; Lit (Word8 64w)];
                                                     Con (SOME (Short «[]»)) []]); Con (SOME (Short «[]»)) []]))
                                        (Con (SOME (Short «::»)) [Lit (Word8 64w); Con (SOME (Short «[]»)) []])
                                        (If
                                           (App (Test Equal (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «v44»); Lit (IntLit 16)])
                                                                (Var (Short «v44»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                        Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 0w)])
                                           (Con (SOME (Short «[]»)) [])
                                           (Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 16w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                   [If
                                                                      (App (Test (Compare Lt) IntT)
                                                                         [Var (Short «v44»); Lit (IntLit 16)])
                                                                      (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                 Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]];
                                                     Lit (Word8 4w)]; Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]));
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 15w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 144w);
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 112w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «v44»); Lit (IntLit 16)])
                                                                (Var (Short «v44»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                                     Lit (Word8 4w)]; Lit (Word8 192w)]; Con (SOME (Short «[]»)) []]]]];
                                   If
                                     (App (Test (Compare Lt) IntT)
                                        [Lit (IntLit 8);
                                         Mat
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «v44»); Lit (IntLit 4)])
                                              (Con (SOME (Short «Z32»)) []) (Con (SOME (Short «Z64»)) []))
                                           [(Pcon (SOME (Short «Z16»)) [],Lit (IntLit 16));
                                            (Pcon (SOME (Short «Z32»)) [],Lit (IntLit 32));
                                            (Pcon (SOME (Short «Z64»)) [],Lit (IntLit 64));
                                            (Pcon (SOME (Short «Z8»)) [Pvar «v39»],Lit (IntLit 8))]])
                                     (Mat
                                        (Mat
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «v44»); Lit (IntLit 4)])
                                              (Con (SOME (Short «Z32»)) []) (Con (SOME (Short «Z64»)) []))
                                           [(Pcon (SOME (Short «Z16»)) [],
                                             Con NONE
                                               [Con (SOME (Short «::»))
                                                  [Lit (Word8 102w);
                                                   If
                                                     (App (Test Equal (WordT W8))
                                                        [App (Arith And (WordT W8))
                                                           [Lit (Word8 112w);
                                                            App (Arith Or (WordT W8))
                                                              [App (Arith And (WordT W8))
                                                                 [Lit (Word8 64w);
                                                                  App (Arith (Shift Lsl) (WordT W8))
                                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                                             [App (FromTo IntT (WordT W8))
                                                                                [If
                                                                                   (App (Test (Compare Lt) IntT)
                                                                                      [Var (Short «v44»);
                                                                                       Lit (IntLit 16)])
                                                                                   (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                              Lit (Word8 4w)]; Lit (Word8 7w)];
                                                                        Lit (Word8 4w)]; Lit (Word8 2w)]];
                                                               App (Arith And (WordT W8))
                                                                 [Lit (Word8 16w);
                                                                  App (Arith (Shift Lsl) (WordT W8))
                                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                             [If
                                                                                (App (Test (Compare Lt) IntT)
                                                                                   [Var (Short «v44»); Lit (IntLit 16)])
                                                                                (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                           Lit (Word8 4w)]; Lit (Word8 7w)];
                                                                     Lit (Word8 4w)]]]]; Lit (Word8 0w)])
                                                     (Con (SOME (Short «[]»)) [])
                                                     (Con (SOME (Short «::»))
                                                        [App (Arith Or (WordT W8))
                                                           [App (Arith And (WordT W8))
                                                              [Lit (Word8 7w); Var (Short «v43»)]; Lit (Word8 64w)];
                                                         Con (SOME (Short «[]»)) []])]; Lit (Word8 1w)]);
                                            (Pcon (SOME (Short «Z32»)) [],
                                             Con NONE
                                               [If
                                                  (App (Test Equal (WordT W8))
                                                     [App (Arith And (WordT W8))
                                                        [Lit (Word8 112w);
                                                         App (Arith Or (WordT W8))
                                                           [App (Arith And (WordT W8))
                                                              [Lit (Word8 64w);
                                                               App (Arith (Shift Lsl) (WordT W8))
                                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                             [If
                                                                                (App (Test (Compare Lt) IntT)
                                                                                   [Var (Short «v44»); Lit (IntLit 16)])
                                                                                (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                           Lit (Word8 4w)]; Lit (Word8 7w)];
                                                                     Lit (Word8 4w)]; Lit (Word8 2w)]];
                                                            App (Arith And (WordT W8))
                                                              [Lit (Word8 16w);
                                                               App (Arith (Shift Lsl) (WordT W8))
                                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                                       [App (FromTo IntT (WordT W8))
                                                                          [If
                                                                             (App (Test (Compare Lt) IntT)
                                                                                [Var (Short «v44»); Lit (IntLit 16)])
                                                                             (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                        Lit (Word8 4w)]; Lit (Word8 7w)];
                                                                  Lit (Word8 4w)]]]]; Lit (Word8 0w)])
                                                  (Con (SOME (Short «[]»)) [])
                                                  (Con (SOME (Short «::»))
                                                     [App (Arith Or (WordT W8))
                                                        [App (Arith And (WordT W8)) [Lit (Word8 7w); Var (Short «v43»)];
                                                         Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]); Lit (Word8 1w)]);
                                            (Pcon (SOME (Short «Z64»)) [],
                                             Con NONE
                                               [Con (SOME (Short «::»))
                                                  [App (Arith Or (WordT W8)) [Var (Short «v43»); Lit (Word8 72w)];
                                                   Con (SOME (Short «[]»)) []]; Lit (Word8 1w)]);
                                            (Pcon (SOME (Short «Z8»)) [Pvar «v40»],
                                             Con NONE
                                               [If
                                                  (Log Andalso (Var (Short «v40»))
                                                     (App Equality
                                                        [If
                                                           (App (Test Equal (WordT W8))
                                                              [App (Arith Or (WordT W8))
                                                                 [App (Arith And (WordT W8))
                                                                    [Lit (Word8 64w);
                                                                     App (Arith (Shift Lsl) (WordT W8))
                                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                   [If
                                                                                      (App (Test (Compare Lt) IntT)
                                                                                         [Var (Short «v44»);
                                                                                          Lit (IntLit 16)])
                                                                                      (Var (Short «v44»))
                                                                                      (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                                              Lit (Word8 7w)]; Lit (Word8 4w)];
                                                                        Lit (Word8 2w)]];
                                                                  App (Arith And (WordT W8))
                                                                    [Lit (Word8 16w);
                                                                     App (Arith (Shift Lsl) (WordT W8))
                                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                                             [App (FromTo IntT (WordT W8))
                                                                                [If
                                                                                   (App (Test (Compare Lt) IntT)
                                                                                      [Var (Short «v44»);
                                                                                       Lit (IntLit 16)])
                                                                                   (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                              Lit (Word8 4w)]; Lit (Word8 7w)];
                                                                        Lit (Word8 4w)]]]; Lit (Word8 0w)])
                                                           (Con (SOME (Short «[]»)) [])
                                                           (Con (SOME (Short «::»))
                                                              [App (Arith Or (WordT W8))
                                                                 [Var (Short «v43»); Lit (Word8 64w)];
                                                               Con (SOME (Short «[]»)) []]); Con (SOME (Short «[]»)) []]))
                                                  (Con (SOME (Short «::»)) [Lit (Word8 64w); Con (SOME (Short «[]»)) []])
                                                  (If
                                                     (App (Test Equal (WordT W8))
                                                        [App (Arith Or (WordT W8))
                                                           [App (Arith And (WordT W8))
                                                              [Lit (Word8 64w);
                                                               App (Arith (Shift Lsl) (WordT W8))
                                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                             [If
                                                                                (App (Test (Compare Lt) IntT)
                                                                                   [Var (Short «v44»); Lit (IntLit 16)])
                                                                                (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                           Lit (Word8 4w)]; Lit (Word8 7w)];
                                                                     Lit (Word8 4w)]; Lit (Word8 2w)]];
                                                            App (Arith And (WordT W8))
                                                              [Lit (Word8 16w);
                                                               App (Arith (Shift Lsl) (WordT W8))
                                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                                       [App (FromTo IntT (WordT W8))
                                                                          [If
                                                                             (App (Test (Compare Lt) IntT)
                                                                                [Var (Short «v44»); Lit (IntLit 16)])
                                                                             (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                        Lit (Word8 4w)]; Lit (Word8 7w)];
                                                                  Lit (Word8 4w)]]]; Lit (Word8 0w)])
                                                     (Con (SOME (Short «[]»)) [])
                                                     (Con (SOME (Short «::»))
                                                        [App (Arith Or (WordT W8)) [Var (Short «v43»); Lit (Word8 64w)];
                                                         Con (SOME (Short «[]»)) []])); Lit (Word8 0w)])])
                                        [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                                          App ListAppend
                                            [Var (Short «v42»);
                                             Con (SOME (Short «::»))
                                               [Lit (Word8 15w);
                                                Con (SOME (Short «::»))
                                                  [Lit (Word8 182w);
                                                   Con (SOME (Short «::»))
                                                     [App (Arith Or (WordT W8))
                                                        [App (Arith (Shift Lsr) (WordT W8))
                                                           [App (Arith And (WordT W8))
                                                              [Lit (Word8 112w);
                                                               App (Arith (Shift Lsl) (WordT W8))
                                                                 [App (FromTo IntT (WordT W8))
                                                                    [If
                                                                       (App (Test (Compare Lt) IntT)
                                                                          [Var (Short «v44»); Lit (IntLit 16)])
                                                                       (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                  Lit (Word8 4w)]]; Lit (Word8 4w)];
                                                         App (Arith Or (WordT W8))
                                                           [App (Arith (Shift Lsl) (WordT W8))
                                                              [App (Arith (Shift Lsr) (WordT W8))
                                                                 [App (Arith And (WordT W8))
                                                                    [Lit (Word8 112w);
                                                                     App (Arith (Shift Lsl) (WordT W8))
                                                                       [App (FromTo IntT (WordT W8))
                                                                          [If
                                                                             (App (Test (Compare Lt) IntT)
                                                                                [Var (Short «v44»); Lit (IntLit 16)])
                                                                             (Var (Short «v44»)) (Lit (IntLit 0))];
                                                                        Lit (Word8 4w)]]; Lit (Word8 4w)];
                                                               Lit (Word8 3w)]; Lit (Word8 192w)]];
                                                      Con (SOME (Short «[]»)) []]]]])]) (Con (SOME (Short «[]»)) [])]]]]]));
                (Pcon (SOME (Short «Idiv»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»; Pvar «v48»],
                 Con (SOME (Short «::»))
                   [Lit (Word8 72w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 137w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 194w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 72w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 193w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 250w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 63w);
                                      Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «v48»); Lit (IntLit 16)])
                                                                (Var (Short «v48»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                        Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                                            Lit (Word8 72w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 247w);
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 112w);
                                                        App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «v48»); Lit (IntLit 16)])
                                                                (Var (Short «v48»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                                     Lit (Word8 4w)]; Lit (Word8 248w)]; Con (SOME (Short «[]»)) []]]]]]]]]]])]);
            (Pcon (SOME (Short «Mem»)) [Pvar «v57»; Pvar «v56»; Pvar «v55»],
             Mat (Var (Short «v55»))
               [(Pcon (SOME (Short «Addr»)) [Pvar «v54»; Pvar «v53»],
                 Mat (Var (Short «v57»))
                   [(Pcon (SOME (Short «Load»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «x64_enc_mem_load»); Var (Short «v56»)]; Var (Short «v54»)];
                        Var (Short «v53»)]);
                    (Pcon (SOME (Short «Load8»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «x64_enc_mem_load8»); Var (Short «v56»)]; Var (Short «v54»)];
                        Var (Short «v53»)]);
                    (Pcon (SOME (Short «Load16»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «x64_enc_mem_load16»); Var (Short «v56»)]; Var (Short «v54»)];
                        Var (Short «v53»)]);
                    (Pcon (SOME (Short «Load32»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «x64_enc_mem_load32»); Var (Short «v56»)]; Var (Short «v54»)];
                        Var (Short «v53»)]);
                    (Pcon (SOME (Short «Store»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «x64_enc_mem_store»); Var (Short «v56»)]; Var (Short «v54»)];
                        Var (Short «v53»)]);
                    (Pcon (SOME (Short «Store8»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «x64_enc_mem_store8»); Var (Short «v56»)]; Var (Short «v54»)];
                        Var (Short «v53»)]);
                    (Pcon (SOME (Short «Store16»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «x64_enc_mem_store16»); Var (Short «v56»)]; Var (Short «v54»)];
                        Var (Short «v53»)]);
                    (Pcon (SOME (Short «Store32»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «x64_enc_mem_store32»); Var (Short «v56»)]; Var (Short «v54»)];
                        Var (Short «v53»)])])]);
            (Pcon (SOME (Short «Fp»)) [Pvar «v100»],
             Mat (Var (Short «v100»))
               [(Pcon (SOME (Short «Fpless»)) [Pvar «v60»; Pvar «v59»; Pvar «v58»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «x64_enc_fpless»); Var (Short «v60»)]; Var (Short «v59»)];
                    Var (Short «v58»)]);
                (Pcon (SOME (Short «Fplessequal»)) [Pvar «v63»; Pvar «v62»; Pvar «v61»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «x64_enc_fplessequal»); Var (Short «v63»)]; Var (Short «v62»)];
                    Var (Short «v61»)]);
                (Pcon (SOME (Short «Fpequal»)) [Pvar «v66»; Pvar «v65»; Pvar «v64»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «x64_enc_fpequal»); Var (Short «v66»)]; Var (Short «v65»)];
                    Var (Short «v64»)]);
                (Pcon (SOME (Short «Fpabs»)) [Pvar «v68»; Pvar «v67»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpabs»); Var (Short «v68»)]; Var (Short «v67»)]);
                (Pcon (SOME (Short «Fpneg»)) [Pvar «v70»; Pvar «v69»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpneg»); Var (Short «v70»)]; Var (Short «v69»)]);
                (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v72»; Pvar «v71»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpsqrt»); Var (Short «v72»)]; Var (Short «v71»)]);
                (Pcon (SOME (Short «Fpadd»)) [Pvar «v75»; Pvar «v74»; Pvar «v73»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpadd»); Var (Short «v75»)]; Var (Short «v73»)]);
                (Pcon (SOME (Short «Fpsub»)) [Pvar «v78»; Pvar «v77»; Pvar «v76»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpsub»); Var (Short «v78»)]; Var (Short «v76»)]);
                (Pcon (SOME (Short «Fpmul»)) [Pvar «v81»; Pvar «v80»; Pvar «v79»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpmul»); Var (Short «v81»)]; Var (Short «v79»)]);
                (Pcon (SOME (Short «Fpdiv»)) [Pvar «v84»; Pvar «v83»; Pvar «v82»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpdiv»); Var (Short «v84»)]; Var (Short «v82»)]);
                (Pcon (SOME (Short «Fpfma»)) [Pvar «v87»; Pvar «v86»; Pvar «v85»],Var (Short «x64_enc_skip»));
                (Pcon (SOME (Short «Fpmov»)) [Pvar «v89»; Pvar «v88»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpmov»); Var (Short «v89»)]; Var (Short «v88»)]);
                (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v92»; Pvar «v91»; Pvar «v90»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpmovtoreg»); Var (Short «v92»)]; Var (Short «v90»)]);
                (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v95»; Pvar «v94»; Pvar «v93»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpmovfromreg»); Var (Short «v95»)]; Var (Short «v94»)]);
                (Pcon (SOME (Short «Fptoint»)) [Pvar «v97»; Pvar «v96»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fptoint»); Var (Short «v97»)]; Var (Short «v96»)]);
                (Pcon (SOME (Short «Fpfromint»)) [Pvar «v99»; Pvar «v98»],
                 App Opapp [App Opapp [Var (Short «x64_enc_fpfromint»); Var (Short «v99»)]; Var (Short «v98»)])])]);
        (Pcon (SOME (Short «Jump_1»)) [Pvar «v102»],App Opapp [Var (Short «x64_enc_jump»); Var (Short «v102»)]);
        (Pcon (SOME (Short «Jumpcmp»)) [Pvar «v108»; Pvar «v107»; Pvar «v106»; Pvar «v105»],
         Mat (Var (Short «v106»))
           [(Pcon (SOME (Short «Reg_1»)) [Pvar «v103»],
             Mat (Var (Short «v108»))
               [(Pcon (SOME (Short «Equal_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_equal_reg»); Var (Short «v107»)]; Var (Short «v103»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Lower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_lower_reg»); Var (Short «v107»)]; Var (Short «v103»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Less_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_less_reg»); Var (Short «v107»)]; Var (Short «v103»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Test»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_test_reg»); Var (Short «v107»)]; Var (Short «v103»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Notequal»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_notequal_reg»); Var (Short «v107»)]; Var (Short «v103»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Notlower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_notlower_reg»); Var (Short «v107»)]; Var (Short «v103»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Notless»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_notless_reg»); Var (Short «v107»)]; Var (Short «v103»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Nottest»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_nottest_reg»); Var (Short «v107»)]; Var (Short «v103»)];
                    Var (Short «v105»)])]);
            (Pcon (SOME (Short «Imm_1»)) [Pvar «v104»],
             Mat (Var (Short «v108»))
               [(Pcon (SOME (Short «Equal_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_equal_imm»); Var (Short «v107»)]; Var (Short «v104»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Lower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_lower_imm»); Var (Short «v107»)]; Var (Short «v104»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Less_1»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_less_imm»); Var (Short «v107»)]; Var (Short «v104»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Test»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_test_imm»); Var (Short «v107»)]; Var (Short «v104»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Notequal»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_notequal_imm»); Var (Short «v107»)]; Var (Short «v104»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Notlower»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_notlower_imm»); Var (Short «v107»)]; Var (Short «v104»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Notless»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_notless_imm»); Var (Short «v107»)]; Var (Short «v104»)];
                    Var (Short «v105»)]);
                (Pcon (SOME (Short «Nottest»)) [],
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «x64_enc_jumpcmp_nottest_imm»); Var (Short «v107»)]; Var (Short «v104»)];
                    Var (Short «v105»)])])]);
        (Pcon (SOME (Short «Call»)) [Pvar «v109»],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Jumpreg»)) [Pvar «v110»],App Opapp [Var (Short «x64_enc_jumpreg»); Var (Short «v110»)]);
        (Pcon (SOME (Short «Loc»)) [Pvar «v112»; Pvar «v111»],
         App Opapp [App Opapp [Var (Short «x64_enc_loc»); Var (Short «v112»)]; Var (Short «v111»)])]) -/
def x64_enc_v : v :=
  Closure (merge_env x64Prog_env_68 (merge_env mipsProg_env_70 init_env)) (implode (lit "v113"))
    (Mat (Ident («namespace».Short (implode (lit "v113"))))
      [(Pcon (some («namespace».Short (implode (lit "Inst")))) [Pvar (implode (lit "v101"))],
          Mat (Ident («namespace».Short (implode (lit "v101"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
                Ident («namespace».Short (implode (lit "x64_enc_skip")))),
              (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "x64_enc_const"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v52"))],
                Mat (Ident («namespace».Short (implode (lit "v52"))))
                  [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                          Pvar (implode (lit "v5"))],
                      Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v3"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_add_reg"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_sub_reg"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_and_reg"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "x64_enc_arith_or_reg"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]),
                                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_xor_reg"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v3")))])]),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v4"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_add_imm"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_sub_imm"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_and_imm"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_or_imm"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_xor_imm"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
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
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_lsl_reg"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v9")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsr")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_lsr_reg"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v9")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Asr")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_asr_reg"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v9")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ror")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_ror_reg"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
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
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_lsl_imm"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v10")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsr")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_lsr_imm"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v10")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Asr")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_asr_imm"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v10")))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ror")))))
                                    [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "x64_enc_arith_ror_imm"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v10")))])])]),
                    (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                        [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                          Pvar (implode (lit "v18"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "x64_enc_arith_longmul"))),
                          Ident («namespace».Short (implode (lit "v18")))]),
                    (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                        [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                          Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "x64_enc_arith_longdiv"))),
                          Ident («namespace».Short (implode (lit "v22")))]),
                    (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                        [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                          Pvar (implode (lit "v27"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_arith_addcarry"))),
                                  Ident («namespace».Short (implode (lit "v30")))],
                              Ident («namespace».Short (implode (lit "v28")))],
                          Ident («namespace».Short (implode (lit "v27")))]),
                    (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                        [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                          Pvar (implode (lit "v31"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_arith_addoverflow"))),
                                  Ident («namespace».Short (implode (lit "v34")))],
                              Ident («namespace».Short (implode (lit "v32")))],
                          Ident («namespace».Short (implode (lit "v31")))]),
                    (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                        [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                          Pvar (implode (lit "v35"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_arith_suboverflow"))),
                                  Ident («namespace».Short (implode (lit "v38")))],
                              Ident («namespace».Short (implode (lit "v36")))],
                          Ident («namespace».Short (implode (lit "v35")))]),
                    (Pcon (some («namespace».Short (implode (lit "Imul"))))
                        [Pvar (implode (lit "v47")), Pvar (implode (lit "v46")), Pvar (implode (lit "v45")),
                          Pvar (implode (lit "v44"))],
                      Let (some (implode (lit "v43")))
                        (App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 64)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [If
                                                          (App (ast.Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "v44"))),
                                                              Lit (IntLit (int_of_num 16))])
                                                          (Ident («namespace».Short (implode (lit "v44"))))
                                                          (Lit (IntLit (int_of_num 0)))],
                                                    Lit (Word8 (n2w 4))],
                                                Lit (Word8 (n2w 7))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 2))]],
                                App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 16)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [If
                                                      (App (ast.Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "v44"))),
                                                          Lit (IntLit (int_of_num 16))])
                                                      (Ident («namespace».Short (implode (lit "v44"))))
                                                      (Lit (IntLit (int_of_num 0)))],
                                                Lit (Word8 (n2w 4))],
                                            Lit (Word8 (n2w 7))],
                                        Lit (Word8 (n2w 4))]]],
                            Lit (Word8 (n2w 4))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.Or (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [Lit (Word8 (n2w 64)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [If
                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                    [Ident («namespace».Short (implode (lit "v47"))),
                                                                      Lit (IntLit (int_of_num 16))])
                                                                  (Ident («namespace».Short (implode (lit "v47"))))
                                                                  (Lit (IntLit (int_of_num 0)))],
                                                            Lit (Word8 (n2w 4))],
                                                        Lit (Word8 (n2w 7))],
                                                    Lit (Word8 (n2w 4))],
                                                Lit (Word8 (n2w 2))]],
                                        App (ast.Arith ast.And (WordT W8))
                                          [Lit (Word8 (n2w 16)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v45"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v45"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 7))],
                                                Lit (Word8 (n2w 4))]]],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 72))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 15)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 175)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                              [App (ast.Arith ast.And (WordT W8))
                                                  [Lit (Word8 (n2w 112)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [If
                                                              (App (ast.Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v45"))),
                                                                  Lit (IntLit (int_of_num 16))])
                                                              (Ident («namespace».Short (implode (lit "v45"))))
                                                              (Lit (IntLit (int_of_num 0)))],
                                                        Lit (Word8 (n2w 4))]],
                                                Lit (Word8 (n2w 4))],
                                            App (ast.Arith ast.Or (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [Lit (Word8 (n2w 112)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [If
                                                                      (App (ast.Test (Compare Lt) IntT)
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v47"))),
                                                                          Lit (IntLit (int_of_num 16))])
                                                                      (Ident («namespace».Short (implode (lit "v47"))))
                                                                      (Lit (IntLit (int_of_num 0)))],
                                                                Lit (Word8 (n2w 4))]],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 192))]],
                                        App ListAppend
                                          [App ListAppend
                                              [If
                                                  (Log Andalso
                                                    (App (ast.Test (Compare Leq) IntT)
                                                      [Lit (IntLit (int_of_num 4)),
                                                        Ident («namespace».Short (implode (lit "v44")))])
                                                    (App Equality
                                                      [If
                                                          (App (ast.Test ast.Equal (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 16)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [If
                                                                                    (App (ast.Test (Compare Lt) IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v44"))),
                                                                                        Lit (IntLit (int_of_num 16))])
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v44"))))
                                                                                    (Lit (IntLit (int_of_num 0)))],
                                                                              Lit (Word8 (n2w 4))],
                                                                          Lit (Word8 (n2w 7))],
                                                                      Lit (Word8 (n2w 4))]],
                                                              Lit (Word8 (n2w 0))])
                                                          (Con (some («namespace».Short (implode (lit "[]")))) [])
                                                          (Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.Or (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [Lit (Word8 (n2w 16)),
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [If
                                                                                            (App
                                                                                              (ast.Test (Compare Lt)
                                                                                                IntT)
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v44"))),
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 16))])
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v44"))))
                                                                                            (Lit
                                                                                              (IntLit (int_of_num 0)))],
                                                                                      Lit (Word8 (n2w 4))],
                                                                                  Lit (Word8 (n2w 7))],
                                                                              Lit (Word8 (n2w 4))]],
                                                                      Lit (Word8 (n2w 4))],
                                                                  Lit (Word8 (n2w 64))],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]))
                                                  (Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 64)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []])
                                                  (If
                                                    (App (ast.Test ast.Equal (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [Lit (Word8 (n2w 16)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [If
                                                                              (App (ast.Test (Compare Lt) IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v44"))),
                                                                                  Lit (IntLit (int_of_num 16))])
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v44"))))
                                                                              (Lit (IntLit (int_of_num 0)))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 7))],
                                                                Lit (Word8 (n2w 4))]],
                                                        Lit (Word8 (n2w 0))])
                                                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                                                    (Con (some («namespace».Short (implode (lit "::"))))
                                                      [App (ast.Arith ast.Or (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [Lit (Word8 (n2w 16)),
                                                                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [If
                                                                                      (App (ast.Test (Compare Lt) IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v44"))),
                                                                                          Lit (IntLit (int_of_num 16))])
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v44"))))
                                                                                      (Lit (IntLit (int_of_num 0)))],
                                                                                Lit (Word8 (n2w 4))],
                                                                            Lit (Word8 (n2w 7))],
                                                                        Lit (Word8 (n2w 4))]],
                                                                Lit (Word8 (n2w 4))],
                                                            Lit (Word8 (n2w 64))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []])),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 15)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 144)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [App (ast.Arith ast.Or (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [Lit (Word8 (n2w 112)),
                                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [If
                                                                                  (App (ast.Test (Compare Lt) IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v44"))),
                                                                                      Lit (IntLit (int_of_num 16))])
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v44"))))
                                                                                  (Lit (IntLit (int_of_num 0)))],
                                                                            Lit (Word8 (n2w 4))]],
                                                                    Lit (Word8 (n2w 4))],
                                                                Lit (Word8 (n2w 192))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                            If
                                              (App (ast.Test (Compare Lt) IntT)
                                                [Lit (IntLit (int_of_num 8)),
                                                  Mat
                                                    (If
                                                      (App (ast.Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "v44"))),
                                                          Lit (IntLit (int_of_num 4))])
                                                      (Con (some («namespace».Short (implode (lit "Z32")))) [])
                                                      (Con (some («namespace».Short (implode (lit "Z64")))) []))
                                                    [(Pcon (some («namespace».Short (implode (lit "Z16")))) [],
                                                        Lit (IntLit (int_of_num 16))),
                                                      (Pcon (some («namespace».Short (implode (lit "Z32")))) [],
                                                        Lit (IntLit (int_of_num 32))),
                                                      (Pcon (some («namespace».Short (implode (lit "Z64")))) [],
                                                        Lit (IntLit (int_of_num 64))),
                                                      (Pcon (some («namespace».Short (implode (lit "Z8"))))
                                                          [Pvar (implode (lit "v39"))],
                                                        Lit (IntLit (int_of_num 8)))]])
                                              (Mat
                                                (Mat
                                                  (If
                                                    (App (ast.Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "v44"))),
                                                        Lit (IntLit (int_of_num 4))])
                                                    (Con (some («namespace».Short (implode (lit "Z32")))) [])
                                                    (Con (some («namespace».Short (implode (lit "Z64")))) []))
                                                  [(Pcon (some («namespace».Short (implode (lit "Z16")))) [],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 102)),
                                                              If
                                                                (App (ast.Test ast.Equal (WordT W8))
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [Lit (Word8 (n2w 112)),
                                                                        App (ast.Arith ast.Or (WordT W8))
                                                                          [App (ast.Arith ast.And (WordT W8))
                                                                              [Lit (Word8 (n2w 64)),
                                                                                App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                                  [If
                                                                                                      (App
                                                                                                        (ast.Test
                                                                                                          (Compare Lt)
                                                                                                          IntT)
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v44"))),
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                16))])
                                                                                                      (Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v44"))))
                                                                                                      (Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            0)))],
                                                                                                Lit (Word8 (n2w 4))],
                                                                                            Lit (Word8 (n2w 7))],
                                                                                        Lit (Word8 (n2w 4))],
                                                                                    Lit (Word8 (n2w 2))]],
                                                                            App (ast.Arith ast.And (WordT W8))
                                                                              [Lit (Word8 (n2w 16)),
                                                                                App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [If
                                                                                                  (App
                                                                                                    (ast.Test
                                                                                                      (Compare Lt) IntT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v44"))),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            16))])
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v44"))))
                                                                                                  (Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 0)))],
                                                                                            Lit (Word8 (n2w 4))],
                                                                                        Lit (Word8 (n2w 7))],
                                                                                    Lit (Word8 (n2w 4))]]]],
                                                                    Lit (Word8 (n2w 0))])
                                                                (Con (some («namespace».Short (implode (lit "[]")))) [])
                                                                (Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App (ast.Arith ast.Or (WordT W8))
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [Lit (Word8 (n2w 7)),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v43")))],
                                                                        Lit (Word8 (n2w 64))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []])],
                                                          Lit (Word8 (n2w 1))]),
                                                    (Pcon (some («namespace».Short (implode (lit "Z32")))) [],
                                                      Con none
                                                        [If
                                                            (App (ast.Test ast.Equal (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [Lit (Word8 (n2w 112)),
                                                                    App (ast.Arith ast.Or (WordT W8))
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [Lit (Word8 (n2w 64)),
                                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [If
                                                                                                  (App
                                                                                                    (ast.Test
                                                                                                      (Compare Lt) IntT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v44"))),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            16))])
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v44"))))
                                                                                                  (Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 0)))],
                                                                                            Lit (Word8 (n2w 4))],
                                                                                        Lit (Word8 (n2w 7))],
                                                                                    Lit (Word8 (n2w 4))],
                                                                                Lit (Word8 (n2w 2))]],
                                                                        App (ast.Arith ast.And (WordT W8))
                                                                          [Lit (Word8 (n2w 16)),
                                                                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                          [If
                                                                                              (App
                                                                                                (ast.Test (Compare Lt)
                                                                                                  IntT)
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v44"))),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 16))])
                                                                                              (Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v44"))))
                                                                                              (Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 0)))],
                                                                                        Lit (Word8 (n2w 4))],
                                                                                    Lit (Word8 (n2w 7))],
                                                                                Lit (Word8 (n2w 4))]]]],
                                                                Lit (Word8 (n2w 0))])
                                                            (Con (some («namespace».Short (implode (lit "[]")))) [])
                                                            (Con (some («namespace».Short (implode (lit "::"))))
                                                              [App (ast.Arith ast.Or (WordT W8))
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [Lit (Word8 (n2w 7)),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v43")))],
                                                                    Lit (Word8 (n2w 64))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]),
                                                          Lit (Word8 (n2w 1))]),
                                                    (Pcon (some («namespace».Short (implode (lit "Z64")))) [],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.Or (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v43"))),
                                                                  Lit (Word8 (n2w 72))],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Lit (Word8 (n2w 1))]),
                                                    (Pcon (some («namespace».Short (implode (lit "Z8"))))
                                                        [Pvar (implode (lit "v40"))],
                                                      Con none
                                                        [If
                                                            (Log Andalso
                                                              (Ident («namespace».Short (implode (lit "v40"))))
                                                              (App Equality
                                                                [If
                                                                    (App (ast.Test ast.Equal (WordT W8))
                                                                      [App (ast.Arith ast.Or (WordT W8))
                                                                          [App (ast.Arith ast.And (WordT W8))
                                                                              [Lit (Word8 (n2w 64)),
                                                                                App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                                  [If
                                                                                                      (App
                                                                                                        (ast.Test
                                                                                                          (Compare Lt)
                                                                                                          IntT)
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v44"))),
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                16))])
                                                                                                      (Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v44"))))
                                                                                                      (Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            0)))],
                                                                                                Lit (Word8 (n2w 4))],
                                                                                            Lit (Word8 (n2w 7))],
                                                                                        Lit (Word8 (n2w 4))],
                                                                                    Lit (Word8 (n2w 2))]],
                                                                            App (ast.Arith ast.And (WordT W8))
                                                                              [Lit (Word8 (n2w 16)),
                                                                                App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [If
                                                                                                  (App
                                                                                                    (ast.Test
                                                                                                      (Compare Lt) IntT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v44"))),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            16))])
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v44"))))
                                                                                                  (Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 0)))],
                                                                                            Lit (Word8 (n2w 4))],
                                                                                        Lit (Word8 (n2w 7))],
                                                                                    Lit (Word8 (n2w 4))]]],
                                                                        Lit (Word8 (n2w 0))])
                                                                    (Con (some («namespace».Short (implode (lit "[]"))))
                                                                      [])
                                                                    (Con (some («namespace».Short (implode (lit "::"))))
                                                                      [App (ast.Arith ast.Or (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v43"))),
                                                                            Lit (Word8 (n2w 64))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]))
                                                            (Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (Word8 (n2w 64)),
                                                                Con (some («namespace».Short (implode (lit "[]")))) []])
                                                            (If
                                                              (App (ast.Test ast.Equal (WordT W8))
                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [Lit (Word8 (n2w 64)),
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W8))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                            [If
                                                                                                (App
                                                                                                  (ast.Test (Compare Lt)
                                                                                                    IntT)
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v44"))),
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          16))])
                                                                                                (Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v44"))))
                                                                                                (Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 0)))],
                                                                                          Lit (Word8 (n2w 4))],
                                                                                      Lit (Word8 (n2w 7))],
                                                                                  Lit (Word8 (n2w 4))],
                                                                              Lit (Word8 (n2w 2))]],
                                                                      App (ast.Arith ast.And (WordT W8))
                                                                        [Lit (Word8 (n2w 16)),
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [If
                                                                                            (App
                                                                                              (ast.Test (Compare Lt)
                                                                                                IntT)
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v44"))),
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 16))])
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v44"))))
                                                                                            (Lit
                                                                                              (IntLit (int_of_num 0)))],
                                                                                      Lit (Word8 (n2w 4))],
                                                                                  Lit (Word8 (n2w 7))],
                                                                              Lit (Word8 (n2w 4))]]],
                                                                  Lit (Word8 (n2w 0))])
                                                              (Con (some («namespace».Short (implode (lit "[]")))) [])
                                                              (Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                    [Ident («namespace».Short (implode (lit "v43"))),
                                                                      Lit (Word8 (n2w 64))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []])),
                                                          Lit (Word8 (n2w 0))])])
                                                [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                                    App ListAppend
                                                      [Ident («namespace».Short (implode (lit "v42"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 15)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (Word8 (n2w 182)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App (ast.Arith ast.Or (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith ast.And (WordT W8))
                                                                              [Lit (Word8 (n2w 112)),
                                                                                App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                      [If
                                                                                          (App
                                                                                            (ast.Test (Compare Lt) IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v44"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 16))])
                                                                                          (Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v44"))))
                                                                                          (Lit
                                                                                            (IntLit (int_of_num 0)))],
                                                                                    Lit (Word8 (n2w 4))]],
                                                                            Lit (Word8 (n2w 4))],
                                                                        App (ast.Arith ast.Or (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                                      [Lit (Word8 (n2w 112)),
                                                                                        App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [If
                                                                                                  (App
                                                                                                    (ast.Test
                                                                                                      (Compare Lt) IntT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v44"))),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            16))])
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v44"))))
                                                                                                  (Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 0)))],
                                                                                            Lit (Word8 (n2w 4))]],
                                                                                    Lit (Word8 (n2w 4))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 192))]],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]])])
                                              (Con (some («namespace».Short (implode (lit "[]")))) [])]]]]])),
                    (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                        [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49")),
                          Pvar (implode (lit "v48"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 72)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 137)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 194)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 72)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 193)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 250)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 63)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith ast.Or (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 16)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [If
                                                                                    (App (ast.Test (Compare Lt) IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v48"))),
                                                                                        Lit (IntLit (int_of_num 16))])
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v48"))))
                                                                                    (Lit (IntLit (int_of_num 0)))],
                                                                              Lit (Word8 (n2w 4))],
                                                                          Lit (Word8 (n2w 7))],
                                                                      Lit (Word8 (n2w 4))]],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 72))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 247)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.Or (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [Lit (Word8 (n2w 112)),
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [If
                                                                                    (App (ast.Test (Compare Lt) IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v48"))),
                                                                                        Lit (IntLit (int_of_num 16))])
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v48"))))
                                                                                    (Lit (IntLit (int_of_num 0)))],
                                                                              Lit (Word8 (n2w 4))]],
                                                                      Lit (Word8 (n2w 4))],
                                                                  Lit (Word8 (n2w 248))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]]]]])]),
              (Pcon (some («namespace».Short (implode (lit "Mem"))))
                  [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                Mat (Ident («namespace».Short (implode (lit "v55"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                      Mat (Ident («namespace».Short (implode (lit "v57"))))
                        [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "x64_enc_mem_load"))),
                                        Ident («namespace».Short (implode (lit "v56")))],
                                    Ident («namespace».Short (implode (lit "v54")))],
                                Ident («namespace».Short (implode (lit "v53")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "x64_enc_mem_load8"))),
                                        Ident («namespace».Short (implode (lit "v56")))],
                                    Ident («namespace».Short (implode (lit "v54")))],
                                Ident («namespace».Short (implode (lit "v53")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "x64_enc_mem_load16"))),
                                        Ident («namespace».Short (implode (lit "v56")))],
                                    Ident («namespace».Short (implode (lit "v54")))],
                                Ident («namespace».Short (implode (lit "v53")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "x64_enc_mem_load32"))),
                                        Ident («namespace».Short (implode (lit "v56")))],
                                    Ident («namespace».Short (implode (lit "v54")))],
                                Ident («namespace».Short (implode (lit "v53")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "x64_enc_mem_store"))),
                                        Ident («namespace».Short (implode (lit "v56")))],
                                    Ident («namespace».Short (implode (lit "v54")))],
                                Ident («namespace».Short (implode (lit "v53")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "x64_enc_mem_store8"))),
                                        Ident («namespace».Short (implode (lit "v56")))],
                                    Ident («namespace».Short (implode (lit "v54")))],
                                Ident («namespace».Short (implode (lit "v53")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "x64_enc_mem_store16"))),
                                        Ident («namespace».Short (implode (lit "v56")))],
                                    Ident («namespace».Short (implode (lit "v54")))],
                                Ident («namespace».Short (implode (lit "v53")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "x64_enc_mem_store32"))),
                                        Ident («namespace».Short (implode (lit "v56")))],
                                    Ident («namespace».Short (implode (lit "v54")))],
                                Ident («namespace».Short (implode (lit "v53")))])])]),
              (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v100"))],
                Mat (Ident («namespace».Short (implode (lit "v100"))))
                  [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                        [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_fpless"))),
                                  Ident («namespace».Short (implode (lit "v60")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                        [Pvar (implode (lit "v63")), Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_fplessequal"))),
                                  Ident («namespace».Short (implode (lit "v63")))],
                              Ident («namespace».Short (implode (lit "v62")))],
                          Ident («namespace».Short (implode (lit "v61")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                        [Pvar (implode (lit "v66")), Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_fpequal"))),
                                  Ident («namespace».Short (implode (lit "v66")))],
                              Ident («namespace».Short (implode (lit "v65")))],
                          Ident («namespace».Short (implode (lit "v64")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                        [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpabs"))),
                              Ident («namespace».Short (implode (lit "v68")))],
                          Ident («namespace».Short (implode (lit "v67")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                        [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpneg"))),
                              Ident («namespace».Short (implode (lit "v70")))],
                          Ident («namespace».Short (implode (lit "v69")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                        [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpsqrt"))),
                              Ident («namespace».Short (implode (lit "v72")))],
                          Ident («namespace».Short (implode (lit "v71")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                        [Pvar (implode (lit "v75")), Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpadd"))),
                              Ident («namespace».Short (implode (lit "v75")))],
                          Ident («namespace».Short (implode (lit "v73")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                        [Pvar (implode (lit "v78")), Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpsub"))),
                              Ident («namespace».Short (implode (lit "v78")))],
                          Ident («namespace».Short (implode (lit "v76")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                        [Pvar (implode (lit "v81")), Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpmul"))),
                              Ident («namespace».Short (implode (lit "v81")))],
                          Ident («namespace».Short (implode (lit "v79")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                        [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpdiv"))),
                              Ident («namespace».Short (implode (lit "v84")))],
                          Ident («namespace».Short (implode (lit "v82")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                        [Pvar (implode (lit "v87")), Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                      Ident («namespace».Short (implode (lit "x64_enc_skip")))),
                    (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                        [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpmov"))),
                              Ident («namespace».Short (implode (lit "v89")))],
                          Ident («namespace».Short (implode (lit "v88")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                        [Pvar (implode (lit "v92")), Pvar (implode (lit "v91")), Pvar (implode (lit "v90"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpmovtoreg"))),
                              Ident («namespace».Short (implode (lit "v92")))],
                          Ident («namespace».Short (implode (lit "v90")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                        [Pvar (implode (lit "v95")), Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpmovfromreg"))),
                              Ident («namespace».Short (implode (lit "v95")))],
                          Ident («namespace».Short (implode (lit "v94")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                        [Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fptoint"))),
                              Ident («namespace».Short (implode (lit "v97")))],
                          Ident («namespace».Short (implode (lit "v96")))]),
                    (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                        [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "x64_enc_fpfromint"))),
                              Ident («namespace».Short (implode (lit "v99")))],
                          Ident («namespace».Short (implode (lit "v98")))])])]),
        (Pcon (some («namespace».Short (implode (lit "Jump_1")))) [Pvar (implode (lit "v102"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "x64_enc_jump"))),
              Ident («namespace».Short (implode (lit "v102")))]),
        (Pcon (some («namespace».Short (implode (lit "Jumpcmp"))))
            [Pvar (implode (lit "v108")), Pvar (implode (lit "v107")), Pvar (implode (lit "v106")),
              Pvar (implode (lit "v105"))],
          Mat (Ident («namespace».Short (implode (lit "v106"))))
            [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v103"))],
                Mat (Ident («namespace».Short (implode (lit "v108"))))
                  [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_equal_reg"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v103")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_lower_reg"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v103")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_less_reg"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v103")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Test")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_test_reg"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v103")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_notequal_reg"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v103")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_notlower_reg"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v103")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_notless_reg"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v103")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_nottest_reg"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v103")))],
                          Ident («namespace».Short (implode (lit "v105")))])]),
              (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v104"))],
                Mat (Ident («namespace».Short (implode (lit "v108"))))
                  [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_equal_imm"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v104")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_lower_imm"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v104")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_less_imm"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v104")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Test")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_test_imm"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v104")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_notequal_imm"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v104")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_notlower_imm"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v104")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_notless_imm"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v104")))],
                          Ident («namespace».Short (implode (lit "v105")))]),
                    (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "x64_enc_jumpcmp_nottest_imm"))),
                                  Ident («namespace».Short (implode (lit "v107")))],
                              Ident («namespace».Short (implode (lit "v104")))],
                          Ident («namespace».Short (implode (lit "v105")))])])]),
        (Pcon (some («namespace».Short (implode (lit "Call")))) [Pvar (implode (lit "v109"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Jumpreg")))) [Pvar (implode (lit "v110"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "x64_enc_jumpreg"))),
              Ident («namespace».Short (implode (lit "v110")))]),
        (Pcon (some («namespace».Short (implode (lit "Loc"))))
            [Pvar (implode (lit "v112")), Pvar (implode (lit "v111"))],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "x64_enc_loc"))),
                  Ident («namespace».Short (implode (lit "v112")))],
              Ident («namespace».Short (implode (lit "v111")))])])

/- HOL4: x64Prog_env_69 = write «x64_enc» x64_enc_v x64Prog_env_68 -/
def x64Prog_env_69 : sem_env v := write (implode (lit "x64_enc")) x64_enc_v x64Prog_env_68

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def x64_config_v : v := (HOL.Aux.specPick fun x => ASM_ASM_CONFIG_TYPE x64_config x ∧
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
          (merge_env x64Prog_env_69 (merge_env mipsProg_env_70 init_env))
          (Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Con (some («namespace».Short (implode (lit "X86_64")))) [],
              Ident («namespace».Short (implode (lit "x64_enc"))),
              App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
              Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (IntLit (int_of_num 4)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (IntLit (int_of_num 5)), Con (some («namespace».Short (implode (lit "[]")))) []]],
              Lit (IntLit (int_of_num 16)), Lit (IntLit (int_of_num 8)),
              App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
              Fun (implode (lit "v2"))
                (Fun (implode (lit "v1"))
                  (Log Andalso
                    (App (ast.Test (Compare Leq) IntT)
                      [Lit (IntLit (-int_of_num 2147483648)), Ident («namespace».Short (implode (lit "v1")))])
                    (App (ast.Test (Compare Leq) IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2147483647))]))),
              Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147483647))],
              Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147483647))],
              Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147483647))],
              Con none [Lit (IntLit (-int_of_num 2147483635)), Lit (IntLit (int_of_num 2147483652))],
              Con none [Lit (IntLit (-int_of_num 2147483635)), Lit (IntLit (int_of_num 2147483652))],
              Con none [Lit (IntLit (-int_of_num 2147483641)), Lit (IntLit (int_of_num 2147483654))]])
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
              [Con (some («namespace».Short (implode (lit "X86_64")))) [],
                Ident («namespace».Short (implode (lit "x64_enc"))),
                App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (IntLit (int_of_num 4)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (IntLit (int_of_num 5)), Con (some («namespace».Short (implode (lit "[]")))) []]],
                Lit (IntLit (int_of_num 16)), Lit (IntLit (int_of_num 8)),
                App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Fun (implode (lit "v2"))
                  (Fun (implode (lit "v1"))
                    (Log Andalso
                      (App (ast.Test (Compare Leq) IntT)
                        [Lit (IntLit (-int_of_num 2147483648)), Ident («namespace».Short (implode (lit "v1")))])
                      (App (ast.Test (Compare Leq) IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2147483647))]))),
                Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147483647))],
                Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147483647))],
                Con none [Lit (IntLit (-int_of_num 2147483648)), Lit (IntLit (int_of_num 2147483647))],
                Con none [Lit (IntLit (-int_of_num 2147483635)), Lit (IntLit (int_of_num 2147483652))],
                Con none [Lit (IntLit (-int_of_num 2147483635)), Lit (IntLit (int_of_num 2147483652))],
                Con none [Lit (IntLit (-int_of_num 2147483641)), Lit (IntLit (int_of_num 2147483654))]]) →
          refs' = [])).val

/- HOL4: x64Prog_env_70 = write «x64_config» x64_config_v x64Prog_env_69 -/
def x64Prog_env_70 : sem_env v := write (implode (lit "x64_config")) x64_config_v x64Prog_env_69

/- HOL4: x64Prog_env_71 = write_mod «x64Prog» x64Prog_env_70 mipsProg_env_70 -/
def x64Prog_env_71 : sem_env v := write_mod (implode (lit "x64Prog")) x64Prog_env_70 mipsProg_env_70

/- HOL4: ∀a b c. x64_enc_Mem_Store a b c = x64_enc (Inst (Mem Store a (Addr b c))) -/
def x64_enc_Mem_Store (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (Mem Store a (Addr b c)))

/- HOL4: ∀a b c. x64_enc_Mem_Store8 a b c = x64_enc (Inst (Mem Store8 a (Addr b c))) -/
def x64_enc_Mem_Store8 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (Mem Store8 a (Addr b c)))

/- HOL4: ∀a b c. x64_enc_Mem_Store32 a b c = x64_enc (Inst (Mem Store32 a (Addr b c))) -/
def x64_enc_Mem_Store32 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (Mem Store32 a (Addr b c)))

/- HOL4: ∀a b c. x64_enc_Mem_Store16 a b c = x64_enc (Inst (Mem Store16 a (Addr b c))) -/
def x64_enc_Mem_Store16 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (Mem Store16 a (Addr b c)))

/- HOL4: ∀a b c. x64_enc_Mem_Load a b c = x64_enc (Inst (Mem Load a (Addr b c))) -/
def x64_enc_Mem_Load (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (Mem Load a (Addr b c)))

/- HOL4: ∀a b c. x64_enc_Mem_Load8 a b c = x64_enc (Inst (Mem Load8 a (Addr b c))) -/
def x64_enc_Mem_Load8 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (Mem Load8 a (Addr b c)))

/- HOL4: ∀a b c. x64_enc_Mem_Load32 a b c = x64_enc (Inst (Mem Load32 a (Addr b c))) -/
def x64_enc_Mem_Load32 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (Mem Load32 a (Addr b c)))

/- HOL4: ∀a b c. x64_enc_Mem_Load16 a b c = x64_enc (Inst (Mem Load16 a (Addr b c))) -/
def x64_enc_Mem_Load16 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (Mem Load16 a (Addr b c)))

/- HOL4: ∀n c. x64_enc_Loc n c = x64_enc (Loc n c) -/
def x64_enc_Loc (n : Nat) (c : Int) : List (word (Fin 8)) := x64_enc (Loc n c)

/- HOL4: ∀c. x64_enc_JumpReg c = x64_enc (JumpReg c) -/
def x64_enc_JumpReg (c : Nat) : List (word (Fin 8)) := x64_enc (JumpReg c)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_Test_Reg n c c0 = x64_enc (JumpCmp Test n (Reg c) c0) -/
def x64_enc_JumpCmp_Test_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp asm.Test n (Reg c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_Test_Imm n c c0 = x64_enc (JumpCmp Test n (Imm c) c0) -/
def x64_enc_JumpCmp_Test_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp asm.Test n (Imm c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_NotTest_Reg n c c0 = x64_enc (JumpCmp NotTest n (Reg c) c0) -/
def x64_enc_JumpCmp_NotTest_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp NotTest n (Reg c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_NotTest_Imm n c c0 = x64_enc (JumpCmp NotTest n (Imm c) c0) -/
def x64_enc_JumpCmp_NotTest_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp NotTest n (Imm c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_NotLower_Reg n c c0 = x64_enc (JumpCmp NotLower n (Reg c) c0) -/
def x64_enc_JumpCmp_NotLower_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp NotLower n (Reg c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_NotLower_Imm n c c0 = x64_enc (JumpCmp NotLower n (Imm c) c0) -/
def x64_enc_JumpCmp_NotLower_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp NotLower n (Imm c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_NotLess_Reg n c c0 = x64_enc (JumpCmp NotLess n (Reg c) c0) -/
def x64_enc_JumpCmp_NotLess_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp NotLess n (Reg c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_NotLess_Imm n c c0 = x64_enc (JumpCmp NotLess n (Imm c) c0) -/
def x64_enc_JumpCmp_NotLess_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp NotLess n (Imm c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_NotEqual_Reg n c c0 = x64_enc (JumpCmp NotEqual n (Reg c) c0) -/
def x64_enc_JumpCmp_NotEqual_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp NotEqual n (Reg c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_NotEqual_Imm n c c0 = x64_enc (JumpCmp NotEqual n (Imm c) c0) -/
def x64_enc_JumpCmp_NotEqual_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp NotEqual n (Imm c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_Lower_Reg n c c0 = x64_enc (JumpCmp Lower n (Reg c) c0) -/
def x64_enc_JumpCmp_Lower_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp Lower n (Reg c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_Lower_Imm n c c0 = x64_enc (JumpCmp Lower n (Imm c) c0) -/
def x64_enc_JumpCmp_Lower_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp Lower n (Imm c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_Less_Reg n c c0 = x64_enc (JumpCmp Less n (Reg c) c0) -/
def x64_enc_JumpCmp_Less_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp asm.Less n (Reg c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_Less_Imm n c c0 = x64_enc (JumpCmp Less n (Imm c) c0) -/
def x64_enc_JumpCmp_Less_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp asm.Less n (Imm c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_Equal_Reg n c c0 = x64_enc (JumpCmp Equal n (Reg c) c0) -/
def x64_enc_JumpCmp_Equal_Reg (n : Nat) (c : Nat) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp asm.Equal n (Reg c) c0)

/- HOL4: ∀n c c0. x64_enc_JumpCmp_Equal_Imm n c c0 = x64_enc (JumpCmp Equal n (Imm c) c0) -/
def x64_enc_JumpCmp_Equal_Imm (n : Nat) (c : Int) (c0 : Int) : List (word (Fin 8)) :=
  x64_enc (JumpCmp asm.Equal n (Imm c) c0)

/- HOL4: ∀c. x64_enc_Jump c = x64_enc (Jump c) -/
def x64_enc_Jump (c : Int) : List (word (Fin 8)) := x64_enc (Jump c)

/- HOL4: ∀a b. x64_enc_FPToInt a b = x64_enc (Inst (FP (FPToInt a b))) -/
def x64_enc_FPToInt (a : Nat) (b : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPToInt a b)))

/- HOL4: ∀a c. x64_enc_FPSub a c = x64_enc (Inst (FP (FPSub a a c))) -/
def x64_enc_FPSub (a : Nat) (c : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPSub a a c)))

/- HOL4: ∀a b. x64_enc_FPSqrt a b = x64_enc (Inst (FP (FPSqrt a b))) -/
def x64_enc_FPSqrt (a : Nat) (b : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPSqrt a b)))

/- HOL4: ∀a b. x64_enc_FPNeg a b = x64_enc (Inst (FP (FPNeg a b))) -/
def x64_enc_FPNeg (a : Nat) (b : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPNeg a b)))

/- HOL4: ∀a c. x64_enc_FPMul a c = x64_enc (Inst (FP (FPMul a a c))) -/
def x64_enc_FPMul (a : Nat) (c : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPMul a a c)))

/- HOL4: ∀a b. x64_enc_FPMovToReg a b = x64_enc (Inst (FP (FPMovToReg a a b))) -/
def x64_enc_FPMovToReg (a : Nat) (b : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPMovToReg a a b)))

/- HOL4: ∀a b. x64_enc_FPMovFromReg a b = x64_enc (Inst (FP (FPMovFromReg a b b))) -/
def x64_enc_FPMovFromReg (a : Nat) (b : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPMovFromReg a b b)))

/- HOL4: ∀a b. x64_enc_FPMov a b = x64_enc (Inst (FP (FPMov a b))) -/
def x64_enc_FPMov (a : Nat) (b : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPMov a b)))

/- HOL4: ∀a b c. x64_enc_FPLessEqual a b c = x64_enc (Inst (FP (FPLessEqual a b c))) -/
def x64_enc_FPLessEqual (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (FP (FPLessEqual a b c)))

/- HOL4: ∀a b c. x64_enc_FPLess a b c = x64_enc (Inst (FP (FPLess a b c))) -/
def x64_enc_FPLess (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPLess a b c)))

/- HOL4: ∀a b. x64_enc_FPFromInt a b = x64_enc (Inst (FP (FPFromInt a b))) -/
def x64_enc_FPFromInt (a : Nat) (b : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPFromInt a b)))

/- HOL4: ∀a b c. x64_enc_FPEqual a b c = x64_enc (Inst (FP (FPEqual a b c))) -/
def x64_enc_FPEqual (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPEqual a b c)))

/- HOL4: ∀a c. x64_enc_FPDiv a c = x64_enc (Inst (FP (FPDiv a a c))) -/
def x64_enc_FPDiv (a : Nat) (c : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPDiv a a c)))

/- HOL4: ∀a c. x64_enc_FPAdd a c = x64_enc (Inst (FP (FPAdd a a c))) -/
def x64_enc_FPAdd (a : Nat) (c : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPAdd a a c)))

/- HOL4: ∀a b. x64_enc_FPAbs a b = x64_enc (Inst (FP (FPAbs a b))) -/
def x64_enc_FPAbs (a : Nat) (b : Nat) : List (word (Fin 8)) := x64_enc (Inst (FP (FPAbs a b)))

/- HOL4: ∀n c. x64_enc_Const n c = x64_enc (Inst (Const n c)) -/
def x64_enc_Const (n : Nat) (c : Int) : List (word (Fin 8)) := x64_enc (Inst (Const n c))

/- HOL4: ∀c. x64_enc_Call c = x64_enc (Call c) -/
def x64_enc_Call (c : Int) : List (word (Fin 8)) := x64_enc (Call c)

/- HOL4: ∀a c. x64_enc_Arith_Xor_Reg a c = x64_enc (Inst (Arith (Binop Xor a a (Reg c)))) -/
def x64_enc_Arith_Xor_Reg (a : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (Binop Xor a a (Reg c))))

/- HOL4: ∀a c. x64_enc_Arith_Xor_Imm a c = x64_enc (Inst (Arith (Binop Xor a a (Imm c)))) -/
def x64_enc_Arith_Xor_Imm (a : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (Binop Xor a a (Imm c))))

/- HOL4: ∀a c d. x64_enc_Arith_SubOverflow a c d = x64_enc (Inst (Arith (SubOverflow a a c d))) -/
def x64_enc_Arith_SubOverflow (a : Nat) (c : Nat) (d : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (SubOverflow a a c d)))

/- HOL4: ∀a c. x64_enc_Arith_Sub_Reg a c = x64_enc (Inst (Arith (Binop Sub a a (Reg c)))) -/
def x64_enc_Arith_Sub_Reg (a : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (Binop asm.Sub a a (Reg c))))

/- HOL4: ∀a c. x64_enc_Arith_Sub_Imm a c = x64_enc (Inst (Arith (Binop Sub a a (Imm c)))) -/
def x64_enc_Arith_Sub_Imm (a : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (Binop asm.Sub a a (Imm c))))

/- HOL4: ∀a c. x64_enc_Arith_Ror_Reg a c = x64_enc (Inst (Arith (Shift Ror a a (Reg c)))) -/
def x64_enc_Arith_Ror_Reg (a : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (asm.Shift Ror a a (Reg c))))

/- HOL4: ∀a c. x64_enc_Arith_Ror_Imm a c = x64_enc (Inst (Arith (Shift Ror a a (Imm c)))) -/
def x64_enc_Arith_Ror_Imm (a : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (asm.Shift Ror a a (Imm c))))

/- HOL4: ∀a b c. x64_enc_Arith_Or_Reg a b c = x64_enc (Inst (Arith (Binop Or a b (Reg c)))) -/
def x64_enc_Arith_Or_Reg (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (Binop asm.Or a b (Reg c))))

/- HOL4: ∀a c. x64_enc_Arith_Or_Imm a c = x64_enc (Inst (Arith (Binop Or a a (Imm c)))) -/
def x64_enc_Arith_Or_Imm (a : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (Binop asm.Or a a (Imm c))))

/- HOL4: ∀a c. x64_enc_Arith_Lsr_Reg a c = x64_enc (Inst (Arith (Shift Lsr a a (Reg c)))) -/
def x64_enc_Arith_Lsr_Reg (a : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (asm.Shift Lsr a a (Reg c))))

/- HOL4: ∀a c. x64_enc_Arith_Lsr_Imm a c = x64_enc (Inst (Arith (Shift Lsr a a (Imm c)))) -/
def x64_enc_Arith_Lsr_Imm (a : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (asm.Shift Lsr a a (Imm c))))

/- HOL4: ∀a c. x64_enc_Arith_Lsl_Reg a c = x64_enc (Inst (Arith (Shift Lsl a a (Reg c)))) -/
def x64_enc_Arith_Lsl_Reg (a : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (asm.Shift Lsl a a (Reg c))))

/- HOL4: ∀a c. x64_enc_Arith_Lsl_Imm a c = x64_enc (Inst (Arith (Shift Lsl a a (Imm c)))) -/
def x64_enc_Arith_Lsl_Imm (a : Nat) (c : Int) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (asm.Shift Lsl a a (Imm c))))

/- HOL4: ∀a. x64_enc_Arith_LongMul a = x64_enc (Inst (Arith (LongMul a a a a))) -/
def x64_enc_Arith_LongMul (a : Nat) : List (word (Fin 8)) := x64_enc (Inst (asm.Arith (LongMul a a a a)))

/- HOL4: ∀a. x64_enc_Arith_LongDiv a = x64_enc (Inst (Arith (LongDiv a a a a a))) -/
def x64_enc_Arith_LongDiv (a : Nat) : List (word (Fin 8)) := x64_enc (Inst (asm.Arith (LongDiv a a a a a)))

/- HOL4: ∀a b c. x64_enc_Arith_Div a b c = x64_enc (Inst (Arith (Div a b c))) -/
def x64_enc_Arith_Div (a : Nat) (b : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (asm.Div a b c)))

/- HOL4: ∀a c. x64_enc_Arith_Asr_Reg a c = x64_enc (Inst (Arith (Shift Asr a a (Reg c)))) -/
def x64_enc_Arith_Asr_Reg (a : Nat) (c : Nat) : List (word (Fin 8)) :=
  x64_enc (Inst (asm.Arith (asm.Shift Asr a a (Reg c))))

end x64Prog
