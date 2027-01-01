import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog1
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

/- HOL4: arm7_enc_arith_suboverflow_v =
  Closure (merge_env arm7Prog_env_32 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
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
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]]];
                                         Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                           Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                            Lit (Word64 16w)]; Lit (Word64 0xE050000000000000w)]]]]; Lit (Word64 32w)]]];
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
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                           Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                                    Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                        Lit (Word64 32w)]; Lit (Word64 16w)]; Lit (Word64 40w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xE0500000000000w)]]]]; Lit (Word64 32w)]]];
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
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                              Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                                    Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                        Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 48w)];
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
                                                           Lit (Word64 32w)]; Lit (Word64 16w)]; Lit (Word64 48w)];
                                                  Lit (Word64 32w)]; Lit (Word64 0xE05000000000w)]]]]; Lit (Word64 32w)]]];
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
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                 Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v2»)]; Lit (Word8 4w)]]];
                                                                 Lit (Word64 4w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
                                                        Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xE000000000w)]]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)];
                                      Lit (Word8 4w)]; Lit (Word8 4w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 160w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 115w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 1w);
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)];
                                                  Lit (Word8 4w)]; Lit (Word8 4w)];
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 160w);
                                               Con (SOME (Short «::»)) [Lit (Word8 99w); Con (SOME (Short «[]»)) []]]]]]]]]]]]])))) -/
def arm7_enc_arith_suboverflow_v : v :=
  Closure (merge_env arm7Prog_env_32 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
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
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v3")))],
                                                          Lit (Word8 (n2w 4))]]],
                                              Lit (Word64 (n2w 4))],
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word8 (n2w 4))]]],
                                                          Lit (Word64 (n2w 4))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 16))],
                                              Lit (Word64 (n2w 16163419062632710144))]]]],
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
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word8 (n2w 4))]]],
                                                          Lit (Word64 (n2w 4))],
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
                                                  Lit (Word64 (n2w 63138355713409024))]]]],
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
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))],
                                                                          Lit (Word8 (n2w 4))]]],
                                                              Lit (Word64 (n2w 4))],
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
                                                              Lit (Word64 (n2w 48))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 246634202005504))]]]],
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
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v3")))],
                                                                              Lit (Word8 (n2w 4))]]],
                                                                  Lit (Word64 (n2w 4))],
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
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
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
                                                                                                  (implode
                                                                                                    (lit "v2")))],
                                                                                          Lit (Word8 (n2w 4))]]],
                                                                              Lit (Word64 (n2w 4))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 16))],
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 962072674304))]]]],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v4")))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 4))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 160)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 115)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 1)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v4")))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 4))],
                                                      Lit (Word8 (n2w 4))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 160)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 99)),
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]))))

/- HOL4: arm7Prog_env_33 = write «arm7_enc_arith_suboverflow» arm7_enc_arith_suboverflow_v arm7Prog_env_32 -/
def arm7Prog_env_33 : sem_env v :=
  write (implode (lit "arm7_enc_arith_suboverflow")) arm7_enc_arith_suboverflow_v arm7Prog_env_32

/- HOL4: arm7_enc_arith_addoverflow_v =
  Closure (merge_env arm7Prog_env_33 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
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
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]]];
                                         Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                           Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                            Lit (Word64 16w)]; Lit (Word64 0xE090000000000000w)]]]]; Lit (Word64 32w)]]];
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
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                           Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                                    Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                        Lit (Word64 32w)]; Lit (Word64 16w)]; Lit (Word64 40w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xE0900000000000w)]]]]; Lit (Word64 32w)]]];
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
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                              Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                                    Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                        Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 48w)];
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
                                                           Lit (Word64 32w)]; Lit (Word64 16w)]; Lit (Word64 48w)];
                                                  Lit (Word64 32w)]; Lit (Word64 0xE09000000000w)]]]]; Lit (Word64 32w)]]];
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
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                 Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v2»)]; Lit (Word8 4w)]]];
                                                                 Lit (Word64 4w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
                                                        Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xE000000000w)]]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)];
                                      Lit (Word8 4w)]; Lit (Word8 4w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 160w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 115w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 1w);
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)];
                                                  Lit (Word8 4w)]; Lit (Word8 4w)];
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 160w);
                                               Con (SOME (Short «::»)) [Lit (Word8 99w); Con (SOME (Short «[]»)) []]]]]]]]]]]]])))) -/
def arm7_enc_arith_addoverflow_v : v :=
  Closure (merge_env arm7Prog_env_33 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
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
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v3")))],
                                                          Lit (Word8 (n2w 4))]]],
                                              Lit (Word64 (n2w 4))],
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word8 (n2w 4))]]],
                                                          Lit (Word64 (n2w 4))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 16))],
                                              Lit (Word64 (n2w 16181433461142192128))]]]],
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
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word8 (n2w 4))]]],
                                                          Lit (Word64 (n2w 4))],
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
                                                  Lit (Word64 (n2w 63208724457586688))]]]],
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
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))],
                                                                          Lit (Word8 (n2w 4))]]],
                                                              Lit (Word64 (n2w 4))],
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
                                                              Lit (Word64 (n2w 48))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 246909079912448))]]]],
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
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v3")))],
                                                                              Lit (Word8 (n2w 4))]]],
                                                                  Lit (Word64 (n2w 4))],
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
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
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
                                                                                                  (implode
                                                                                                    (lit "v2")))],
                                                                                          Lit (Word8 (n2w 4))]]],
                                                                              Lit (Word64 (n2w 4))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 16))],
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 962072674304))]]]],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v4")))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 4))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 160)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 115)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 1)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v4")))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 4))],
                                                      Lit (Word8 (n2w 4))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 160)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 99)),
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]))))

/- HOL4: arm7Prog_env_34 = write «arm7_enc_arith_addoverflow» arm7_enc_arith_addoverflow_v arm7Prog_env_33 -/
def arm7Prog_env_34 : sem_env v :=
  write (implode (lit "arm7_enc_arith_addoverflow")) arm7_enc_arith_addoverflow_v arm7Prog_env_33

/- HOL4: arm7_enc_arith_addcarry_v =
  Closure (merge_env arm7Prog_env_34 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                          Lit (Word8 80w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 227w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)];
                                         Lit (Word8 4w)]; Lit (Word8 112w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 3w);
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
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v3»)]; Lit (Word8 4w)]]];
                                                                 Lit (Word64 4w)]; Lit (Word64 32w)];
                                                           App (Arith Or (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                         [App (FromTo (WordT W8) IntT)
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v1»)]; Lit (Word8 4w)]]];
                                                                       Lit (Word64 4w)]; Lit (Word64 32w)];
                                                                 Lit (Word64 12w)];
                                                              App (Arith Or (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v2»)]; Lit (Word8 4w)]]];
                                                                          Lit (Word64 4w)]; Lit (Word64 32w)];
                                                                    Lit (Word64 16w)]; Lit (Word64 0xE0B0000000000000w)]]]];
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
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v3»)]; Lit (Word8 4w)]]];
                                                                          Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v1»)];
                                                                                         Lit (Word8 4w)]]];
                                                                                Lit (Word64 4w)]; Lit (Word64 32w)];
                                                                          Lit (Word64 12w)]; Lit (Word64 40w)];
                                                                    Lit (Word64 32w)];
                                                                 App (Arith Or (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith (Shift Lsl) (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [App (FromTo (WordT W8) IntT)
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v2»)];
                                                                                            Lit (Word8 4w)]]];
                                                                                   Lit (Word64 4w)]; Lit (Word64 32w)];
                                                                             Lit (Word64 16w)]; Lit (Word64 40w)];
                                                                       Lit (Word64 32w)];
                                                                    Lit (Word64 0xE0B00000000000w)]]]];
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
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v3»)];
                                                                                      Lit (Word8 4w)]]];
                                                                             Lit (Word64 4w)]; Lit (Word64 32w)];
                                                                       Lit (Word64 48w)]; Lit (Word64 32w)];
                                                                 App (Arith Or (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith (Shift Lsl) (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [App (FromTo (WordT W8) IntT)
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v1»)];
                                                                                            Lit (Word8 4w)]]];
                                                                                   Lit (Word64 4w)]; Lit (Word64 32w)];
                                                                             Lit (Word64 12w)]; Lit (Word64 48w)];
                                                                       Lit (Word64 32w)];
                                                                    App (Arith Or (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith (Shift Lsl) (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                                                     [App (FromTo IntT (WordT W64))
                                                                                        [App (FromTo (WordT W8) IntT)
                                                                                           [App
                                                                                              (Arith (Shift Lsl)
                                                                                                 (WordT W8))
                                                                                              [App
                                                                                                 (FromTo IntT (WordT W8))
                                                                                                 [Var (Short «v2»)];
                                                                                               Lit (Word8 4w)]]];
                                                                                      Lit (Word64 4w)];
                                                                                   Lit (Word64 32w)]; Lit (Word64 16w)];
                                                                             Lit (Word64 48w)]; Lit (Word64 32w)];
                                                                       Lit (Word64 0xE0B000000000w)]]]];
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
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v3»)];
                                                                                         Lit (Word8 4w)]]];
                                                                                Lit (Word64 4w)]; Lit (Word64 32w)];
                                                                          Lit (Word64 56w)]; Lit (Word64 32w)];
                                                                    App (Arith Or (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith (Shift Lsl) (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                                                     [App (FromTo IntT (WordT W64))
                                                                                        [App (FromTo (WordT W8) IntT)
                                                                                           [App
                                                                                              (Arith (Shift Lsl)
                                                                                                 (WordT W8))
                                                                                              [App
                                                                                                 (FromTo IntT (WordT W8))
                                                                                                 [Var (Short «v1»)];
                                                                                               Lit (Word8 4w)]]];
                                                                                      Lit (Word64 4w)];
                                                                                   Lit (Word64 32w)]; Lit (Word64 12w)];
                                                                             Lit (Word64 56w)]; Lit (Word64 32w)];
                                                                       App (Arith Or (WordT W64))
                                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [App (FromTo (WordT W8) IntT)
                                                                                              [App
                                                                                                 (Arith (Shift Lsl)
                                                                                                    (WordT W8))
                                                                                                 [App
                                                                                                    (FromTo IntT
                                                                                                       (WordT W8))
                                                                                                    [Var (Short «v2»)];
                                                                                                  Lit (Word8 4w)]]];
                                                                                         Lit (Word64 4w)];
                                                                                      Lit (Word64 32w)];
                                                                                   Lit (Word64 16w)]; Lit (Word64 56w)];
                                                                             Lit (Word64 32w)];
                                                                          Lit (Word64 0xE000000000w)]]]];
                                                              Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 0w);
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                                 Lit (Word8 4w)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 160w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 51w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 1w);
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v4»)]; Lit (Word8 4w)];
                                                                          Lit (Word8 4w)]; Lit (Word8 4w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 160w);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 35w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]])))) -/
def arm7_enc_arith_addcarry_v : v :=
  Closure (merge_env arm7Prog_env_34 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))],
                          Lit (Word8 (n2w 80))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 227)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Or (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v4")))],
                                                  Lit (Word8 (n2w 4))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 112))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 3)),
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
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v3")))],
                                                                                          Lit (Word8 (n2w 4))]]],
                                                                              Lit (Word64 (n2w 4))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      App (ast.Arith ast.Or (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [App (FromTo (WordT W8) IntT)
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
                                                                                                    (Word8 (n2w 4))]]],
                                                                                      Lit (Word64 (n2w 4))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 12))],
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
                                                                                                          (n2w 4))]]],
                                                                                          Lit (Word64 (n2w 4))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit
                                                                                (Word64 (n2w 16190440660396933120))]]]],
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
                                                                                                          (n2w 4))]]],
                                                                                          Lit (Word64 (n2w 4))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 40))],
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
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo
                                                                                                          (WordT W8)
                                                                                                          IntT)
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
                                                                                                                    4))]]],
                                                                                                  Lit (Word64 (n2w 4))],
                                                                                              Lit (Word64 (n2w 32))],
                                                                                          Lit (Word64 (n2w 12))],
                                                                                      Lit (Word64 (n2w 40))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              App (ast.Arith ast.Or (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [App
                                                                                                            (FromTo
                                                                                                              (WordT W8)
                                                                                                              IntT)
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
                                                                                                                              "v2")))],
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        4))]]],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 4))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 32))],
                                                                                              Lit (Word64 (n2w 16))],
                                                                                          Lit (Word64 (n2w 40))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 63243908829675520))]]]],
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
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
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
                                                                                                                      "v3")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                4))]]],
                                                                                              Lit (Word64 (n2w 4))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 48))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              App (ast.Arith ast.Or (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsr)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [App
                                                                                                            (FromTo
                                                                                                              (WordT W8)
                                                                                                              IntT)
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
                                                                                                                        4))]]],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 4))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 32))],
                                                                                              Lit (Word64 (n2w 12))],
                                                                                          Lit (Word64 (n2w 48))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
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
                                                                                                        [App
                                                                                                            (FromTo IntT
                                                                                                              (WordT
                                                                                                                W64))
                                                                                                            [App
                                                                                                                (FromTo
                                                                                                                  (WordT
                                                                                                                    W8)
                                                                                                                  IntT)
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
                                                                                                                                  "v2")))],
                                                                                                                      Lit
                                                                                                                        (Word8
                                                                                                                          (n2w
                                                                                                                            4))]]],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w 4))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 32))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 16))],
                                                                                              Lit (Word64 (n2w 48))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 247046518865920))]]]],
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
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo
                                                                                                          (WordT W8)
                                                                                                          IntT)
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
                                                                                                                          "v3")))],
                                                                                                              Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    4))]]],
                                                                                                  Lit (Word64 (n2w 4))],
                                                                                              Lit (Word64 (n2w 32))],
                                                                                          Lit (Word64 (n2w 56))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  App (ast.Arith ast.Or (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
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
                                                                                                        [App
                                                                                                            (FromTo IntT
                                                                                                              (WordT
                                                                                                                W64))
                                                                                                            [App
                                                                                                                (FromTo
                                                                                                                  (WordT
                                                                                                                    W8)
                                                                                                                  IntT)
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
                                                                                                                            4))]]],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w 4))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 32))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 12))],
                                                                                              Lit (Word64 (n2w 56))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      App (ast.Arith ast.Or (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith
                                                                                                      (ast.Shift Lsl)
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          (ast.Shift
                                                                                                            Lsl)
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
                                                                                                                [App
                                                                                                                    (FromTo
                                                                                                                      (WordT
                                                                                                                        W8)
                                                                                                                      IntT)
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
                                                                                                                                      "v2")))],
                                                                                                                          Lit
                                                                                                                            (Word8
                                                                                                                              (n2w
                                                                                                                                4))]]],
                                                                                                              Lit
                                                                                                                (Word64
                                                                                                                  (n2w
                                                                                                                    4))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                32))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w 16))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 56))],
                                                                                              Lit (Word64 (n2w 32))],
                                                                                          Lit
                                                                                            (Word64
                                                                                              (n2w 962072674304))]]]],
                                                                          Lit (Word64 (n2w 32))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v4")))],
                                                                              Lit (Word8 (n2w 4))],
                                                                          Lit (Word8 (n2w 4))],
                                                                      Lit (Word8 (n2w 4))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 160)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 51)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 1)),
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
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v4")))],
                                                                                              Lit (Word8 (n2w 4))],
                                                                                          Lit (Word8 (n2w 4))],
                                                                                      Lit (Word8 (n2w 4))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 160)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (Word8 (n2w 35)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]]]]]]]]]]]]]]]]]]]]))))

/- HOL4: arm7Prog_env_35 = write «arm7_enc_arith_addcarry» arm7_enc_arith_addcarry_v arm7Prog_env_34 -/
def arm7Prog_env_35 : sem_env v :=
  write (implode (lit "arm7_enc_arith_addcarry")) arm7_enc_arith_addcarry_v arm7Prog_env_34

/- HOL4: arm7_enc_arith_longmul_v =
  Closure (merge_env arm7Prog_env_35 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                    Lit (Word8 144w)];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                          Lit (Word8 4w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                          Lit (Word8 128w)]; Con (SOME (Short «::»)) [Lit (Word8 224w); Con (SOME (Short «[]»)) []]]]])))) -/
def arm7_enc_arith_longmul_v : v :=
  Closure (merge_env arm7Prog_env_35 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 4))],
                  Lit (Word8 (n2w 144))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                              Lit (Word8 (n2w 4))],
                          Lit (Word8 (n2w 4))],
                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))],
                          Lit (Word8 (n2w 4))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))],
                          Lit (Word8 (n2w 128))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 224)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: arm7Prog_env_36 = write «arm7_enc_arith_longmul» arm7_enc_arith_longmul_v arm7Prog_env_35 -/
def arm7Prog_env_36 : sem_env v :=
  write (implode (lit "arm7_enc_arith_longmul")) arm7_enc_arith_longmul_v arm7Prog_env_35

/- HOL4: arm7_enc_arith_longdiv_v =
  Closure (merge_env arm7Prog_env_36 (merge_env ag32Prog_env_72 init_env)) «v1»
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
def arm7_enc_arith_longdiv_v : v :=
  Closure (merge_env arm7Prog_env_36 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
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

/- HOL4: arm7Prog_env_37 = write «arm7_enc_arith_longdiv» arm7_enc_arith_longdiv_v arm7Prog_env_36 -/
def arm7Prog_env_37 : sem_env v :=
  write (implode (lit "arm7_enc_arith_longdiv")) arm7_enc_arith_longdiv_v arm7Prog_env_36

/- HOL4: arm7_enc_arith_imul_v =
  Closure (merge_env arm7Prog_env_37 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                    Lit (Word8 144w)];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                          Lit (Word8 4w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                          Lit (Word8 192w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 224w);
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
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                               App (Arith Or (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT)
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                                    Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                        Lit (Word64 32w)]; Lit (Word64 16w)];
                                                  Lit (Word64 0xE1500FC000000000w)]]]; Lit (Word64 32w)]]];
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
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                                       Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                           Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
                                                  App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64))
                                                                      [App (FromTo (WordT W8) IntT)
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v4»)]; Lit (Word8 4w)]]];
                                                                    Lit (Word64 4w)]; Lit (Word64 32w)];
                                                              Lit (Word64 16w)]; Lit (Word64 40w)]; Lit (Word64 32w)];
                                                     Lit (Word64 0xE1500F00000000w)]]]; Lit (Word64 32w)]]];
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
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 4w)]]];
                                                                 Lit (Word64 4w)]; Lit (Word64 32w)]; Lit (Word64 48w)];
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
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v4»)]; Lit (Word8 4w)]]];
                                                                       Lit (Word64 4w)]; Lit (Word64 32w)];
                                                                 Lit (Word64 16w)]; Lit (Word64 48w)]; Lit (Word64 32w)];
                                                        Lit (Word64 0xE15000000000w)]]]; Lit (Word64 32w)]]];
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
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v1»)]; Lit (Word8 4w)]]];
                                                                    Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v4»)]; Lit (Word8 4w)]]];
                                                                          Lit (Word64 4w)]; Lit (Word64 32w)];
                                                                    Lit (Word64 16w)]; Lit (Word64 56w)];
                                                              Lit (Word64 32w)]; Lit (Word64 0xE100000000w)]]];
                                                  Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)];
                                                  Lit (Word8 4w)]; Lit (Word8 4w)];
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 160w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 3w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 1w);
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                                 Lit (Word8 4w)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 160w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 19w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])))) -/
def arm7_enc_arith_imul_v : v :=
  Closure (merge_env arm7Prog_env_37 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith ast.Or (WordT W8))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 4))],
                  Lit (Word8 (n2w 144))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                              Lit (Word8 (n2w 4))],
                          Lit (Word8 (n2w 4))],
                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))],
                          Lit (Word8 (n2w 4))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))],
                          Lit (Word8 (n2w 192))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 224)),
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
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))],
                                                                          Lit (Word8 (n2w 4))]]],
                                                              Lit (Word64 (n2w 4))],
                                                          Lit (Word64 (n2w 32))],
                                                      App (ast.Arith ast.Or (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [App (FromTo (WordT W8) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4")))],
                                                                                  Lit (Word8 (n2w 4))]]],
                                                                      Lit (Word64 (n2w 4))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 16))],
                                                          Lit (Word64 (n2w 16235493973978775552))]]],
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
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word8 (n2w 4))]]],
                                                                          Lit (Word64 (n2w 4))],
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
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v4")))],
                                                                                              Lit (Word8 (n2w 4))]]],
                                                                                  Lit (Word64 (n2w 4))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 16))],
                                                                      Lit (Word64 (n2w 40))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 63419895114629120))]]],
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
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v1")))],
                                                                                          Lit (Word8 (n2w 4))]]],
                                                                              Lit (Word64 (n2w 4))],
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
                                                                                                  Lit
                                                                                                    (Word8 (n2w 4))]]],
                                                                                      Lit (Word64 (n2w 4))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 48))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 247733713633280))]]],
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
                                                                                            (ast.Arith (ast.Shift Lsl)
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (FromTo IntT (WordT W8))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v1")))],
                                                                                              Lit (Word8 (n2w 4))]]],
                                                                                  Lit (Word64 (n2w 4))],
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
                                                                                            [App
                                                                                                (FromTo (WordT W8) IntT)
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
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 4))]]],
                                                                                          Lit (Word64 (n2w 4))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 56))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 966367641600))]]],
                                                          Lit (Word64 (n2w 32))]]],
                                              Lit (Word8 (n2w 0))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 0)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v4")))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 4))],
                                                      Lit (Word8 (n2w 4))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (Word8 (n2w 160)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 3)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 1)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v4")))],
                                                                              Lit (Word8 (n2w 4))],
                                                                          Lit (Word8 (n2w 4))],
                                                                      Lit (Word8 (n2w 4))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 160)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 19)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]]]]]]]]]]]))))

/- HOL4: arm7Prog_env_38 = write «arm7_enc_arith_imul» arm7_enc_arith_imul_v arm7Prog_env_37 -/
def arm7Prog_env_38 : sem_env v :=
  write (implode (lit "arm7_enc_arith_imul")) arm7_enc_arith_imul_v arm7Prog_env_37

/- HOL4: arm7_enc_arith_idiv_v =
  Closure (merge_env arm7Prog_env_38 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])))) -/
def arm7_enc_arith_idiv_v : v :=
  Closure (merge_env arm7Prog_env_38 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: arm7Prog_env_39 = write «arm7_enc_arith_idiv» arm7_enc_arith_idiv_v arm7Prog_env_38 -/
def arm7Prog_env_39 : sem_env v :=
  write (implode (lit "arm7_enc_arith_idiv")) arm7_enc_arith_idiv_v arm7Prog_env_38

/- HOL4: arm7_enc_arith_div_v =
  Closure (merge_env arm7Prog_env_39 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [Lit (Word8 0w);
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_div_v : v :=
  Closure (merge_env arm7Prog_env_39 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 0)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_40 = write «arm7_enc_arith_div» arm7_enc_arith_div_v arm7Prog_env_39 -/
def arm7Prog_env_40 : sem_env v :=
  write (implode (lit "arm7_enc_arith_div")) arm7_enc_arith_div_v arm7Prog_env_39

/- HOL4: arm7_enc_arith_ror_imm_v =
  Closure (merge_env arm7Prog_env_40 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                    Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 8w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [Let (SOME «k») (Var (Short «v3»))
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                                Lit (Word8 3w)]]; Lit (Word8 3w)]; Lit (Word8 7w)]; Lit (Word8 96w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 120w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [Let (SOME «k») (Var (Short «v3»))
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                                   Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)]]; Lit (Word8 3w)];
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 4w)]];
                 Con (SOME (Short «::»))
                   [Lit (Word8 160w); Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_ror_imm_v : v :=
  Closure (merge_env arm7Prog_env_40 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 8)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                    Lit (Word8 (n2w 3))]],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 7))],
                    Lit (Word8 (n2w 96))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 120)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 3))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 160)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_41 = write «arm7_enc_arith_ror_imm» arm7_enc_arith_ror_imm_v arm7Prog_env_40 -/
def arm7Prog_env_41 : sem_env v :=
  write (implode (lit "arm7_enc_arith_ror_imm")) arm7_enc_arith_ror_imm_v arm7Prog_env_40

/- HOL4: arm7_enc_arith_asr_imm_v =
  Closure (merge_env arm7Prog_env_41 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                    Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [If
                         (App (Test Equal IntT)
                            [Let (SOME «k») (Var (Short «v3»))
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                  (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)));
                             Lit (IntLit 32)]) (Lit (Word8 0w))
                         (App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 8w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [Let (SOME «k») (Var (Short «v3»))
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                                   Lit (Word8 3w)]]; Lit (Word8 3w)]); Lit (Word8 7w)]; Lit (Word8 64w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 4w)];
                    If
                      (App (Test Equal IntT)
                         [Let (SOME «k») (Var (Short «v3»))
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                               (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)));
                          Lit (IntLit 32)]) (Lit (Word8 0w))
                      (App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 120w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [Let (SOME «k») (Var (Short «v3»))
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                              (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                                      Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)]]; Lit (Word8 3w)])];
                 Con (SOME (Short «::»))
                   [Lit (Word8 160w); Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_asr_imm_v : v :=
  Closure (merge_env arm7Prog_env_41 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [If
                          (App (ast.Test ast.Equal IntT)
                            [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                                (If
                                  (App (ast.Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (App (ast.Arith ast.Sub IntT)
                                    [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                                  (Ident («namespace».Short (implode (lit "k"))))),
                              Lit (IntLit (int_of_num 32))])
                          (Lit (Word8 (n2w 0)))
                          (App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 8)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                      Lit (Word8 (n2w 3))]],
                              Lit (Word8 (n2w 3))]),
                        Lit (Word8 (n2w 7))],
                    Lit (Word8 (n2w 64))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))],
                    If
                      (App (ast.Test ast.Equal IntT)
                        [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                            (If
                              (App (ast.Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (App (ast.Arith ast.Sub IntT)
                                [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                              (Ident («namespace».Short (implode (lit "k"))))),
                          Lit (IntLit (int_of_num 32))])
                      (Lit (Word8 (n2w 0)))
                      (App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 120)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 3))]],
                          Lit (Word8 (n2w 3))])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 160)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_42 = write «arm7_enc_arith_asr_imm» arm7_enc_arith_asr_imm_v arm7Prog_env_41 -/
def arm7Prog_env_42 : sem_env v :=
  write (implode (lit "arm7_enc_arith_asr_imm")) arm7_enc_arith_asr_imm_v arm7Prog_env_41

/- HOL4: arm7_enc_arith_lsr_imm_v =
  Closure (merge_env arm7Prog_env_42 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                    Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [If
                         (App (Test Equal IntT)
                            [Let (SOME «k») (Var (Short «v3»))
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                  (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)));
                             Lit (IntLit 32)]) (Lit (Word8 0w))
                         (App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 8w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [Let (SOME «k») (Var (Short «v3»))
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                                   Lit (Word8 3w)]]; Lit (Word8 3w)]); Lit (Word8 7w)]; Lit (Word8 32w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 4w)];
                    If
                      (App (Test Equal IntT)
                         [Let (SOME «k») (Var (Short «v3»))
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                               (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)));
                          Lit (IntLit 32)]) (Lit (Word8 0w))
                      (App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 120w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [Let (SOME «k») (Var (Short «v3»))
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                              (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                                      Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)]]; Lit (Word8 3w)])];
                 Con (SOME (Short «::»))
                   [Lit (Word8 160w); Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_lsr_imm_v : v :=
  Closure (merge_env arm7Prog_env_42 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [If
                          (App (ast.Test ast.Equal IntT)
                            [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                                (If
                                  (App (ast.Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (App (ast.Arith ast.Sub IntT)
                                    [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                                  (Ident («namespace».Short (implode (lit "k"))))),
                              Lit (IntLit (int_of_num 32))])
                          (Lit (Word8 (n2w 0)))
                          (App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 8)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                      Lit (Word8 (n2w 3))]],
                              Lit (Word8 (n2w 3))]),
                        Lit (Word8 (n2w 7))],
                    Lit (Word8 (n2w 32))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))],
                    If
                      (App (ast.Test ast.Equal IntT)
                        [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                            (If
                              (App (ast.Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (App (ast.Arith ast.Sub IntT)
                                [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                              (Ident («namespace».Short (implode (lit "k"))))),
                          Lit (IntLit (int_of_num 32))])
                      (Lit (Word8 (n2w 0)))
                      (App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 120)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 3))]],
                          Lit (Word8 (n2w 3))])],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 160)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_43 = write «arm7_enc_arith_lsr_imm» arm7_enc_arith_lsr_imm_v arm7Prog_env_42 -/
def arm7Prog_env_43 : sem_env v :=
  write (implode (lit "arm7_enc_arith_lsr_imm")) arm7_enc_arith_lsr_imm_v arm7Prog_env_42

/- HOL4: arm7_enc_arith_lsl_imm_v =
  Closure (merge_env arm7Prog_env_43 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                    Lit (Word8 4w)];
                 App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 8w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [Let (SOME «k») (Var (Short «v3»))
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                     (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                             Lit (Word8 3w)]]; Lit (Word8 3w)]; Lit (Word8 7w)]];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 120w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [Let (SOME «k») (Var (Short «v3»))
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                                   Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)]]; Lit (Word8 3w)];
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 4w)]];
                 Con (SOME (Short «::»))
                   [Lit (Word8 160w); Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_lsl_imm_v : v :=
  Closure (merge_env arm7Prog_env_43 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 8)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                                      (If
                                        (App (ast.Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (App (ast.Arith ast.Sub IntT)
                                          [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                                        (Ident («namespace».Short (implode (lit "k")))))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 7))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 120)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 3))]],
                        Lit (Word8 (n2w 3))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 160)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_44 = write «arm7_enc_arith_lsl_imm» arm7_enc_arith_lsl_imm_v arm7Prog_env_43 -/
def arm7Prog_env_44 : sem_env v :=
  write (implode (lit "arm7_enc_arith_lsl_imm")) arm7_enc_arith_lsl_imm_v arm7Prog_env_43

/- HOL4: arm7_enc_arith_ror_reg_v =
  Closure (merge_env arm7Prog_env_44 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                    Lit (Word8 4w)]; Lit (Word8 112w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 4w)]];
                 Con (SOME (Short «::»))
                   [Lit (Word8 160w); Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_ror_reg_v : v :=
  Closure (merge_env arm7Prog_env_44 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 112))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 160)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_45 = write «arm7_enc_arith_ror_reg» arm7_enc_arith_ror_reg_v arm7Prog_env_44 -/
def arm7Prog_env_45 : sem_env v :=
  write (implode (lit "arm7_enc_arith_ror_reg")) arm7_enc_arith_ror_reg_v arm7Prog_env_44

/- HOL4: arm7_enc_arith_asr_reg_v =
  Closure (merge_env arm7Prog_env_45 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                    Lit (Word8 4w)]; Lit (Word8 80w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 4w)]];
                 Con (SOME (Short «::»))
                   [Lit (Word8 160w); Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_asr_reg_v : v :=
  Closure (merge_env arm7Prog_env_45 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 80))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 160)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_46 = write «arm7_enc_arith_asr_reg» arm7_enc_arith_asr_reg_v arm7Prog_env_45 -/
def arm7Prog_env_46 : sem_env v :=
  write (implode (lit "arm7_enc_arith_asr_reg")) arm7_enc_arith_asr_reg_v arm7Prog_env_45

/- HOL4: arm7_enc_arith_lsr_reg_v =
  Closure (merge_env arm7Prog_env_46 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                    Lit (Word8 4w)]; Lit (Word8 48w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 4w)]];
                 Con (SOME (Short «::»))
                   [Lit (Word8 160w); Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_lsr_reg_v : v :=
  Closure (merge_env arm7Prog_env_46 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 48))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 160)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_47 = write «arm7_enc_arith_lsr_reg» arm7_enc_arith_lsr_reg_v arm7Prog_env_46 -/
def arm7Prog_env_47 : sem_env v :=
  write (implode (lit "arm7_enc_arith_lsr_reg")) arm7_enc_arith_lsr_reg_v arm7Prog_env_46

/- HOL4: arm7_enc_arith_lsl_reg_v =
  Closure (merge_env arm7Prog_env_47 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                    Lit (Word8 4w)]; Lit (Word8 16w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                    App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 4w)]];
                 Con (SOME (Short «::»))
                   [Lit (Word8 160w); Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_lsl_reg_v : v :=
  Closure (merge_env arm7Prog_env_47 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 16))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 4))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 160)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_48 = write «arm7_enc_arith_lsl_reg» arm7_enc_arith_lsl_reg_v arm7Prog_env_47 -/
def arm7Prog_env_48 : sem_env v :=
  write (implode (lit "arm7_enc_arith_lsl_reg")) arm7_enc_arith_lsl_reg_v arm7Prog_env_47

/- HOL4: arm7_enc_arith_add_imm_v =
  Closure (merge_env arm7Prog_env_48 (merge_env ag32Prog_env_72 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)]])
             [(Pcon (SOME (Short «None»)) [],
               Con (SOME (Short «::»))
                 [Lit (Word8 0w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               Con (SOME (Short «::»))
                 [App (Arith (Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                       [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                             [App (Arith And (WordT W64)) [Lit (Word64 0xFF0000000000000w); Var (Short «v1»)];
                              Lit (Word64 52w)]]]; Lit (Word8 0w)];
                  Con (SOME (Short «::»))
                    [App (Arith Or (WordT W8))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [Lit (Word64 0xF0000000000000w);
                                       App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                          Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                        App (Arith (Shift Lsl) (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 4w)]];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 128w)]; Con (SOME (Short «::»)) [Lit (Word8 226w); Con (SOME (Short «[]»)) []]]]])]))) -/
def arm7_enc_arith_add_imm_v : v :=
  Closure (merge_env arm7Prog_env_48 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                  Lit (Word64 (n2w 32))]])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1148417904979476480)),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Lit (Word64 (n2w 52))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 67553994410557440)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (Word64 (n2w 60))],
                                                  Lit (Word64 (n2w 52))]],
                                          Lit (Word64 (n2w 52))]]],
                              Lit (Word8 (n2w 0))],
                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 128))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 226)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))

/- HOL4: arm7Prog_env_49 = write «arm7_enc_arith_add_imm» arm7_enc_arith_add_imm_v arm7Prog_env_48 -/
def arm7Prog_env_49 : sem_env v :=
  write (implode (lit "arm7_enc_arith_add_imm")) arm7_enc_arith_add_imm_v arm7Prog_env_48

/- HOL4: arm7_enc_arith_sub_imm_v =
  Closure (merge_env arm7Prog_env_49 (merge_env ag32Prog_env_72 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)]])
             [(Pcon (SOME (Short «None»)) [],
               Con (SOME (Short «::»))
                 [Lit (Word8 0w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               Con (SOME (Short «::»))
                 [App (Arith (Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                       [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                             [App (Arith And (WordT W64)) [Lit (Word64 0xFF0000000000000w); Var (Short «v1»)];
                              Lit (Word64 52w)]]]; Lit (Word8 0w)];
                  Con (SOME (Short «::»))
                    [App (Arith Or (WordT W8))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [Lit (Word64 0xF0000000000000w);
                                       App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                          Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                        App (Arith (Shift Lsl) (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 4w)]];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 64w)]; Con (SOME (Short «::»)) [Lit (Word8 226w); Con (SOME (Short «[]»)) []]]]])]))) -/
def arm7_enc_arith_sub_imm_v : v :=
  Closure (merge_env arm7Prog_env_49 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                  Lit (Word64 (n2w 32))]])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1148417904979476480)),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Lit (Word64 (n2w 52))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 67553994410557440)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (Word64 (n2w 60))],
                                                  Lit (Word64 (n2w 52))]],
                                          Lit (Word64 (n2w 52))]]],
                              Lit (Word8 (n2w 0))],
                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 64))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 226)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))

/- HOL4: arm7Prog_env_50 = write «arm7_enc_arith_sub_imm» arm7_enc_arith_sub_imm_v arm7Prog_env_49 -/
def arm7Prog_env_50 : sem_env v :=
  write (implode (lit "arm7_enc_arith_sub_imm")) arm7_enc_arith_sub_imm_v arm7Prog_env_49

/- HOL4: arm7_enc_arith_and_imm_v =
  Closure (merge_env arm7Prog_env_50 (merge_env ag32Prog_env_72 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)]])
             [(Pcon (SOME (Short «None»)) [],
               Con (SOME (Short «::»))
                 [Lit (Word8 0w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               Con (SOME (Short «::»))
                 [App (Arith (Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                       [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                             [App (Arith And (WordT W64)) [Lit (Word64 0xFF0000000000000w); Var (Short «v1»)];
                              Lit (Word64 52w)]]]; Lit (Word8 0w)];
                  Con (SOME (Short «::»))
                    [App (Arith Or (WordT W8))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [Lit (Word64 0xF0000000000000w);
                                       App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                          Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                        App (Arith (Shift Lsl) (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 4w)]];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsr) (WordT W8))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                        Con (SOME (Short «::»)) [Lit (Word8 226w); Con (SOME (Short «[]»)) []]]]])]))) -/
def arm7_enc_arith_and_imm_v : v :=
  Closure (merge_env arm7Prog_env_50 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                  Lit (Word64 (n2w 32))]])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1148417904979476480)),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Lit (Word64 (n2w 52))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 67553994410557440)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (Word64 (n2w 60))],
                                                  Lit (Word64 (n2w 52))]],
                                          Lit (Word64 (n2w 52))]]],
                              Lit (Word8 (n2w 0))],
                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 226)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))

/- HOL4: arm7Prog_env_51 = write «arm7_enc_arith_and_imm» arm7_enc_arith_and_imm_v arm7Prog_env_50 -/
def arm7Prog_env_51 : sem_env v :=
  write (implode (lit "arm7_enc_arith_and_imm")) arm7_enc_arith_and_imm_v arm7Prog_env_50

/- HOL4: arm7_enc_arith_or_imm_v =
  Closure (merge_env arm7Prog_env_51 (merge_env ag32Prog_env_72 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)]])
             [(Pcon (SOME (Short «None»)) [],
               Con (SOME (Short «::»))
                 [Lit (Word8 0w);
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               Con (SOME (Short «::»))
                 [App (Arith (Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                       [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                             [App (Arith And (WordT W64)) [Lit (Word64 0xFF0000000000000w); Var (Short «v1»)];
                              Lit (Word64 52w)]]]; Lit (Word8 0w)];
                  Con (SOME (Short «::»))
                    [App (Arith Or (WordT W8))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [Lit (Word64 0xF0000000000000w);
                                       App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                          Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                        App (Arith (Shift Lsl) (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 4w)]];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 128w)]; Con (SOME (Short «::»)) [Lit (Word8 227w); Con (SOME (Short «[]»)) []]]]])]))) -/
def arm7_enc_arith_or_imm_v : v :=
  Closure (merge_env arm7Prog_env_51 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                  Lit (Word64 (n2w 32))]])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1148417904979476480)),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Lit (Word64 (n2w 52))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 67553994410557440)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (Word64 (n2w 60))],
                                                  Lit (Word64 (n2w 52))]],
                                          Lit (Word64 (n2w 52))]]],
                              Lit (Word8 (n2w 0))],
                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 128))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 227)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))

/- HOL4: arm7Prog_env_52 = write «arm7_enc_arith_or_imm» arm7_enc_arith_or_imm_v arm7Prog_env_51 -/
def arm7Prog_env_52 : sem_env v :=
  write (implode (lit "arm7_enc_arith_or_imm")) arm7_enc_arith_or_imm_v arm7Prog_env_51

/- HOL4: arm7_enc_arith_xor_imm_v =
  Closure (merge_env arm7Prog_env_52 (merge_env ag32Prog_env_72 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit (-1))])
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
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]]];
                                         Lit (Word64 4w)]; Lit (Word64 32w)];
                                   App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT)
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]]];
                                               Lit (Word64 4w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                      Lit (Word64 0xE1E0000000000000w)]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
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
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                           Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                         Lit (Word64 0xE1E00000000000w)]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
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
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                              Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                                    Lit (Word8 4w)]]]; Lit (Word64 4w)];
                                                        Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 48w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xE1E000000000w)]]]; Lit (Word64 32w)]]];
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
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                 Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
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
                                                  Lit (Word64 32w)]; Lit (Word64 0xE100000000w)]]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
             (Mat
                (App Opapp
                   [Var (Short «encodearmimmediate»);
                    App (Arith (Shift Lsl) (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)]])
                [(Pcon (SOME (Short «None»)) [],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64)) [Lit (Word64 0xFF0000000000000w); Var (Short «v1»)];
                                 Lit (Word64 52w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [Lit (Word64 0xF0000000000000w);
                                          App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                             Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                           App (Arith (Shift Lsl) (WordT W8))
                             [App (Arith (Shift Lsr) (WordT W8))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                              Lit (Word8 4w)]];
                        Con (SOME (Short «::»))
                          [App (Arith Or (WordT W8))
                             [App (Arith (Shift Lsr) (WordT W8))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                              Lit (Word8 32w)]; Con (SOME (Short «::»)) [Lit (Word8 226w); Con (SOME (Short «[]»)) []]]]])])))) -/
def arm7_enc_arith_xor_imm_v : v :=
  Closure (merge_env arm7Prog_env_52 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (If
          (App (ast.Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (-int_of_num 1))])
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
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v3")))],
                                                          Lit (Word8 (n2w 4))]]],
                                              Lit (Word64 (n2w 4))],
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
                                          Lit (Word64 (n2w 16276009053316972544))]]],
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
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word8 (n2w 4))]]],
                                                          Lit (Word64 (n2w 4))],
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
                                              Lit (Word64 (n2w 63578160364519424))]]],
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
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))],
                                                                          Lit (Word8 (n2w 4))]]],
                                                              Lit (Word64 (n2w 4))],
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
                                                  Lit (Word64 (n2w 248352188923904))]]],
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
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v3")))],
                                                                              Lit (Word8 (n2w 4))]]],
                                                                  Lit (Word64 (n2w 4))],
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
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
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
                                                      Lit (Word64 (n2w 966367641600))]]],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                    Lit (Word64 (n2w 32))]])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 1148417904979476480)),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Lit (Word64 (n2w 52))]]],
                        Lit (Word8 (n2w 0))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 67553994410557440)),
                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v1"))),
                                                        Lit (Word64 (n2w 60))],
                                                    Lit (Word64 (n2w 52))]],
                                            Lit (Word64 (n2w 52))]]],
                                Lit (Word8 (n2w 0))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 32))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 226)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]))))

/- HOL4: arm7Prog_env_53 = write «arm7_enc_arith_xor_imm» arm7_enc_arith_xor_imm_v arm7Prog_env_52 -/
def arm7Prog_env_53 : sem_env v :=
  write (implode (lit "arm7_enc_arith_xor_imm")) arm7_enc_arith_xor_imm_v arm7Prog_env_52

/- HOL4: arm7_enc_arith_add_reg_v =
  Closure (merge_env arm7Prog_env_53 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith And (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)];
                    App (Arith Sub (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                          App (Arith Sub (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                       Lit (Word8 4w)]; Lit (Word8 4w)];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                             App (Arith Sub (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                          Lit (Word8 4w)]; Lit (Word8 128w)];
                    Con (SOME (Short «::»)) [Lit (Word8 224w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_add_reg_v : v :=
  Closure (merge_env arm7Prog_env_53 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                        Lit (Word8 (n2w 4))],
                    App (ast.Arith ast.Sub (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 16))]],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            App (ast.Arith ast.Sub (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 16))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                App (ast.Arith ast.Sub (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 16))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 128))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 224)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_54 = write «arm7_enc_arith_add_reg» arm7_enc_arith_add_reg_v arm7Prog_env_53 -/
def arm7Prog_env_54 : sem_env v :=
  write (implode (lit "arm7_enc_arith_add_reg")) arm7_enc_arith_add_reg_v arm7Prog_env_53

/- HOL4: arm7_enc_arith_sub_reg_v =
  Closure (merge_env arm7Prog_env_54 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith And (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)];
                    App (Arith Sub (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                          App (Arith Sub (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                       Lit (Word8 4w)]; Lit (Word8 4w)];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                             App (Arith Sub (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                          Lit (Word8 4w)]; Lit (Word8 64w)];
                    Con (SOME (Short «::»)) [Lit (Word8 224w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_sub_reg_v : v :=
  Closure (merge_env arm7Prog_env_54 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                        Lit (Word8 (n2w 4))],
                    App (ast.Arith ast.Sub (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 16))]],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            App (ast.Arith ast.Sub (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 16))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                App (ast.Arith ast.Sub (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 16))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 64))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 224)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_55 = write «arm7_enc_arith_sub_reg» arm7_enc_arith_sub_reg_v arm7Prog_env_54 -/
def arm7Prog_env_55 : sem_env v :=
  write (implode (lit "arm7_enc_arith_sub_reg")) arm7_enc_arith_sub_reg_v arm7Prog_env_54

/- HOL4: arm7_enc_arith_and_reg_v =
  Closure (merge_env arm7Prog_env_55 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith And (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)];
                    App (Arith Sub (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                          App (Arith Sub (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                       Lit (Word8 4w)]; Lit (Word8 4w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                          App (Arith Sub (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                       Lit (Word8 4w)]; Con (SOME (Short «::»)) [Lit (Word8 224w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_and_reg_v : v :=
  Closure (merge_env arm7Prog_env_55 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                        Lit (Word8 (n2w 4))],
                    App (ast.Arith ast.Sub (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 16))]],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            App (ast.Arith ast.Sub (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 16))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            App (ast.Arith ast.Sub (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 16))]],
                        Lit (Word8 (n2w 4))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 224)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_56 = write «arm7_enc_arith_and_reg» arm7_enc_arith_and_reg_v arm7Prog_env_55 -/
def arm7Prog_env_56 : sem_env v :=
  write (implode (lit "arm7_enc_arith_and_reg")) arm7_enc_arith_and_reg_v arm7Prog_env_55

/- HOL4: arm7_enc_arith_or_reg_v =
  Closure (merge_env arm7Prog_env_56 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith And (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)];
                    App (Arith Sub (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                          App (Arith Sub (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                       Lit (Word8 4w)]; Lit (Word8 4w)];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                             App (Arith Sub (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                          Lit (Word8 4w)]; Lit (Word8 128w)];
                    Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_or_reg_v : v :=
  Closure (merge_env arm7Prog_env_56 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                        Lit (Word8 (n2w 4))],
                    App (ast.Arith ast.Sub (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 16))]],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            App (ast.Arith ast.Sub (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 16))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                App (ast.Arith ast.Sub (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 16))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 128))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_57 = write «arm7_enc_arith_or_reg» arm7_enc_arith_or_reg_v arm7Prog_env_56 -/
def arm7Prog_env_57 : sem_env v :=
  write (implode (lit "arm7_enc_arith_or_reg")) arm7_enc_arith_or_reg_v arm7Prog_env_56

/- HOL4: arm7_enc_arith_xor_reg_v =
  Closure (merge_env arm7Prog_env_57 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith And (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)];
                    App (Arith Sub (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                          App (Arith Sub (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                       Lit (Word8 4w)]; Lit (Word8 4w)];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)];
                             App (Arith Sub (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8)) [Lit (Word8 32w); Lit (Word8 3w)]; Lit (Word8 16w)]];
                          Lit (Word8 4w)]; Lit (Word8 32w)];
                    Con (SOME (Short «::»)) [Lit (Word8 224w); Con (SOME (Short «[]»)) []]]]]))) -/
def arm7_enc_arith_xor_reg_v : v :=
  Closure (merge_env arm7Prog_env_57 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                        Lit (Word8 (n2w 4))],
                    App (ast.Arith ast.Sub (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 16))]],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 4))],
                            App (ast.Arith ast.Sub (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8)) [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 16))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 4))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                App (ast.Arith ast.Sub (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [Lit (Word8 (n2w 32)), Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 16))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 32))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 224)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: arm7Prog_env_58 = write «arm7_enc_arith_xor_reg» arm7_enc_arith_xor_reg_v arm7Prog_env_57 -/
def arm7Prog_env_58 : sem_env v :=
  write (implode (lit "arm7_enc_arith_xor_reg")) arm7_enc_arith_xor_reg_v arm7Prog_env_57

/- HOL4: arm7_enc_fpless_v =
  Closure (merge_env arm7Prog_env_58 (merge_env ag32Prog_env_72 init_env)) «v1»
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                            Lit (Word64 12w)]; Lit (Word64 0xEEB40BC000000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                       Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                        Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 40w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xEEB40B00000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                                            [Var (Short «v2»)]; Lit (Word8 3w)];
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
                                                                            [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                     Lit (Word64 48w)]; Lit (Word64 32w)]; Lit (Word64 0xEEB400000000w)]]]]];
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
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 8w);
                                                                    App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)];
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
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                                                 Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                        Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xEE00000000w)]]]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 16w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 250w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 241w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 238w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                                               Lit (Word8 4w)]; Lit (Word8 4w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 160w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 227w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 1w);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 4w)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 160w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 179w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 0w);
                                                              Con (SOME (Short «::»))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 4w)];
                                                                       Lit (Word8 4w)]; Lit (Word8 4w)];
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Word8 160w);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 99w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]))) -/
def arm7_enc_fpless_v : v :=
  Closure (merge_env arm7Prog_env_58 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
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
                                                                                    (implode (lit "v2")))],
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
                                                                                    (implode (lit "v2")))],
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
                                                                                                (implode (lit "v2")))],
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
                                                                                                (implode (lit "v2")))],
                                                                                        Lit (Word8 (n2w 3))]]]],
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
                                                                                                      (lit "v2")))],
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
                                                                                                          (lit "v3")))],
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
                                                                                                      (lit "v2")))],
                                                                                            Lit (Word8 (n2w 3))]]]],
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
                                                                                                          (lit "v2")))],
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
                                                                                                                "v3")))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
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
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v1")))],
                                                            Lit (Word8 (n2w 4))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 4))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 160)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 227)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 1)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Lit (Word8 (n2w 4))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (Word8 (n2w 160)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (Word8 (n2w 179)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (Word8 (n2w 0)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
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
                                                                                            Lit (Word8 (n2w 4))],
                                                                                        Lit (Word8 (n2w 4))],
                                                                                    Lit (Word8 (n2w 4))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (Word8 (n2w 160)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (Word8 (n2w 99)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]]])))

/- HOL4: arm7Prog_env_59 = write «arm7_enc_fpless» arm7_enc_fpless_v arm7Prog_env_58 -/
def arm7Prog_env_59 : sem_env v := write (implode (lit "arm7_enc_fpless")) arm7_enc_fpless_v arm7Prog_env_58

/- HOL4: arm7_enc_fplessequal_v =
  Closure (merge_env arm7Prog_env_59 (merge_env ag32Prog_env_72 init_env)) «v1»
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                            Lit (Word64 12w)]; Lit (Word64 0xEEB40BC000000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                       Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                        Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 40w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xEEB40B00000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                                            [Var (Short «v2»)]; Lit (Word8 3w)];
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
                                                                            [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                     Lit (Word64 48w)]; Lit (Word64 32w)]; Lit (Word64 0xEEB400000000w)]]]]];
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
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 8w);
                                                                    App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)];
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
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                                                 Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                        Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xEE00000000w)]]]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 16w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 250w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 241w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 238w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                                               Lit (Word8 4w)]; Lit (Word8 4w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 160w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 227w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 1w);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 4w)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 160w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 211w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 0w);
                                                              Con (SOME (Short «::»))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 4w)];
                                                                       Lit (Word8 4w)]; Lit (Word8 4w)];
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Word8 160w);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 99w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]))) -/
def arm7_enc_fplessequal_v : v :=
  Closure (merge_env arm7Prog_env_59 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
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
                                                                                    (implode (lit "v2")))],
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
                                                                                    (implode (lit "v2")))],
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
                                                                                                (implode (lit "v2")))],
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
                                                                                                (implode (lit "v2")))],
                                                                                        Lit (Word8 (n2w 3))]]]],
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
                                                                                                      (lit "v2")))],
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
                                                                                                          (lit "v3")))],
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
                                                                                                      (lit "v2")))],
                                                                                            Lit (Word8 (n2w 3))]]]],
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
                                                                                                          (lit "v2")))],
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
                                                                                                                "v3")))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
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
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v1")))],
                                                            Lit (Word8 (n2w 4))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 4))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 160)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 227)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 1)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Lit (Word8 (n2w 4))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (Word8 (n2w 160)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (Word8 (n2w 211)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (Word8 (n2w 0)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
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
                                                                                            Lit (Word8 (n2w 4))],
                                                                                        Lit (Word8 (n2w 4))],
                                                                                    Lit (Word8 (n2w 4))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (Word8 (n2w 160)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (Word8 (n2w 99)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]]])))

/- HOL4: arm7Prog_env_60 = write «arm7_enc_fplessequal» arm7_enc_fplessequal_v arm7Prog_env_59 -/
def arm7Prog_env_60 : sem_env v :=
  write (implode (lit "arm7_enc_fplessequal")) arm7_enc_fplessequal_v arm7Prog_env_59

/- HOL4: arm7_enc_fpequal_v =
  Closure (merge_env arm7Prog_env_60 (merge_env ag32Prog_env_72 init_env)) «v1»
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                            Lit (Word64 12w)]; Lit (Word64 0xEEB40BC000000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                       Lit (Word8 3w)]]]]; Lit (Word64 3w)];
                                                        Lit (Word64 32w)]; Lit (Word64 12w)]; Lit (Word64 40w)];
                                               Lit (Word64 32w)]; Lit (Word64 0xEEB40B00000000w)]]]]]; Lit (Word64 32w)]]];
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
                                                                            [Var (Short «v2»)]; Lit (Word8 3w)];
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
                                                                            [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                                              Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                     Lit (Word64 48w)]; Lit (Word64 32w)]; Lit (Word64 0xEEB400000000w)]]]]];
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
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 8w);
                                                                    App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)];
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
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)]]]];
                                                                 Lit (Word64 3w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                                        Lit (Word64 56w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xEE00000000w)]]]]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 16w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 250w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 241w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 238w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                                               Lit (Word8 4w)]; Lit (Word8 4w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 160w);
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 227w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 1w);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 4w)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 160w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 3w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 0w);
                                                              Con (SOME (Short «::»))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v1»)]; Lit (Word8 4w)];
                                                                       Lit (Word8 4w)]; Lit (Word8 4w)];
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Word8 160w);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 99w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]))) -/
def arm7_enc_fpequal_v : v :=
  Closure (merge_env arm7Prog_env_60 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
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
                                                                                    (implode (lit "v2")))],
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
                                                                                    (implode (lit "v2")))],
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
                                                                                                (implode (lit "v2")))],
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
                                                                                                (implode (lit "v2")))],
                                                                                        Lit (Word8 (n2w 3))]]]],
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
                                                                                                      (lit "v2")))],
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
                                                                                                          (lit "v3")))],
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
                                                                                                      (lit "v2")))],
                                                                                            Lit (Word8 (n2w 3))]]]],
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
                                                                                                          (lit "v2")))],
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
                                                                                                                "v3")))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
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
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v1")))],
                                                            Lit (Word8 (n2w 4))],
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 4))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 160)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 227)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 1)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Lit (Word8 (n2w 4))],
                                                                        Lit (Word8 (n2w 4))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (Word8 (n2w 160)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (Word8 (n2w 3)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (Word8 (n2w 0)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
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
                                                                                            Lit (Word8 (n2w 4))],
                                                                                        Lit (Word8 (n2w 4))],
                                                                                    Lit (Word8 (n2w 4))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (Word8 (n2w 160)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (Word8 (n2w 99)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]]])))

/- HOL4: arm7Prog_env_61 = write «arm7_enc_fpequal» arm7_enc_fpequal_v arm7Prog_env_60 -/
def arm7Prog_env_61 : sem_env v := write (implode (lit "arm7_enc_fpequal")) arm7_enc_fpequal_v arm7Prog_env_60

/- HOL4: arm7_enc_fpabs_v =
  Closure (merge_env arm7Prog_env_61 (merge_env ag32Prog_env_72 init_env)) «v1»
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
                                         Lit (Word64 12w)]; Lit (Word64 0xEEB00BC000000000w)]]]]]; Lit (Word64 32w)]]];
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
def arm7_enc_fpabs_v : v :=
  Closure (merge_env arm7Prog_env_61 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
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
                                              Lit (Word64 (n2w 17199259896189550592))]]]]],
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

/- HOL4: arm7Prog_env_62 = write «arm7_enc_fpabs» arm7_enc_fpabs_v arm7Prog_env_61 -/
def arm7Prog_env_62 : sem_env v := write (implode (lit "arm7_enc_fpabs")) arm7_enc_fpabs_v arm7Prog_env_61

/- HOL4: arm7_enc_fpneg_v =
  Closure (merge_env arm7Prog_env_62 (merge_env ag32Prog_env_72 init_env)) «v1»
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
                                         Lit (Word64 12w)]; Lit (Word64 0xEEB10B4000000000w)]]]]]; Lit (Word64 32w)]]];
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
                                            Lit (Word64 32w)]; Lit (Word64 0xEEB10B00000000w)]]]]]; Lit (Word64 32w)]]];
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
                                               Lit (Word64 32w)]; Lit (Word64 0xEEB100000000w)]]]]]; Lit (Word64 32w)]]];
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
def arm7_enc_fpneg_v : v :=
  Closure (merge_env arm7Prog_env_62 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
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
                                              Lit (Word64 (n2w 17199540821410447360))]]]]],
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
                                                  Lit (Word64 (n2w 67185705259892736))]]]]],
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
                                                      Lit (Word64 (n2w 262443976622080))]]]]],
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

/- HOL4: arm7Prog_env_63 = write «arm7_enc_fpneg» arm7_enc_fpneg_v arm7Prog_env_62 -/
def arm7Prog_env_63 : sem_env v := write (implode (lit "arm7_enc_fpneg")) arm7_enc_fpneg_v arm7Prog_env_62

end arm7Prog
